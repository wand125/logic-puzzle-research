import SumBound.Geometry

namespace Cutoff
open Circle Cycle

/-- A single gap may be reserved by the ray hitting a 2 at its invisible bend. -/
def Reserved (P : Puzzle) (C : Cycle) (p i : C.Idx) : Prop :=
  ∃ c ∈ P.cells, P.label c = .two ∧ p ∈ C.old c ∧ next p ∈ C.old c ∧
    next p ∉ C.contacts ∧ i ∈ C.rays c

def Slot (P : Puzzle) (C : Cycle) (hm : (marked P C).Nonempty) (p i : C.Idx) : Prop :=
  Receives P C hm p i ∨ Reserved P C p i

theorem two_edges_cell {C : Cycle} {p : C.Idx} {c d : Cell}
    (h : p ∈ C.old c) (h' : next p ∈ C.old c)
    (k : p ∈ C.old d) (k' : next p ∈ C.old d) : c = d := by
  have ne : C.edge p ≠ C.edge (next p) := fun e => next_ne (by have := C.long; omega)
    (C.edge_injective e).symm
  rw [old_of_edge] at h h' k k'
  obtain ⟨x,y⟩ := c
  obtain ⟨u,v⟩ := d
  simp only [Cell.sides,Finset.mem_insert,Finset.mem_singleton] at h h' k k'
  rcases h with a|a|a|a <;> rcases h' with b|b|b|b <;>
    simp [a,b] at k k' ne <;> apply Prod.ext <;> dsimp <;> omega

/-- At a singleton gap an ordinary assignment is at the central vertex or
restores the incidence of its left or right bounding edge. -/
theorem singleton_slot {P : Puzzle} {C : Cycle} {p i : C.Idx} (hm : (marked P C).Nonempty)
    (hp : next p ∈ marked P C) (h : Receives P C hm p i) :
    i = next p ∨ (∀ c ∈ P.cells, gain C c i = bit (p ∈ C.old c)) ∨
      (∀ c ∈ P.cells, gain C c i = bit (next p ∈ C.old c)) := by
  classical
  have hf : following (marked P C) hm p = next p := by
    have v := following_min _ hm p hp
    rw [dist_self] at v
    exact dist_inj (next p) (by rw [dist_self]; omega)
  have hn := C.long
  have hd : dist p (next p) = 1 := by simp [dist_next,show 1 < C.length by omega]
  obtain ⟨t,ht,hi,hg⟩ := h
  rw [hf,hd] at ht
  have eq (c) (hc : c ∈ P.cells) := hg c hc
  change ∀ c, c ∈ P.cells → gain C c i =
    (if t = 0 then bit (p ∈ C.old c) else if t = dist p (following (marked P C) hm p) + 1
     then bit (following (marked P C) hm p ∈ C.old c) else 0) at eq
  rw [hf,hd] at eq
  interval_cases t
  · exact Or.inr (Or.inl (by simpa using eq))
  · exact Or.inl (by rw [hi]; exact dist_inj p (by rw [dist_go _ (by omega),hd]))
  · exact Or.inr (Or.inr (by simpa using eq))

theorem slot_injective {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    {a b p : C.Idx} (ha : a ∈ C.contacts) (hb : b ∈ C.contacts)
    (sa : Slot P C (Finset.card_pos.mp (by have := two_marks hu; omega)) p a)
    (sb : Slot P C (Finset.card_pos.mp (by have := two_marks hu; omega)) p b) : a = b := by
  classical
  have matchOne {i j : C.Idx} (hi : i ∈ C.contacts)
      (s : Receives P C (Finset.card_pos.mp (by have := two_marks hu; omega)) p i)
      (r : Reserved P C p j) : i = j := by
    obtain ⟨c,hc,lab,e,f,n,hit⟩ := r
    have pn := mem_marked.mpr ⟨c,hc,f⟩
    have hits : i ∈ C.rays c := by
      rcases singleton_slot _ pn s with eq|l|l
      · exact (n (eq ▸ hi)).elim
      · simpa [gain,bit,e] using l c hc
      · simpa [gain,bit,f] using l c hc
    have k := hu.1 c hc
    rw [lab] at k
    have small := (C.side_bounds c (Or.inr k)).1
    rw [show C.count c = 2 from k] at small
    exact Finset.card_le_one.mp (by simpa using small) i hits j hit
  rcases sa with a₁|a₁ <;> rcases sb with b₁|b₁
  · exact receives_inj (two_marks hu) (separated_of_unique hu) ha hb a₁ b₁
  · exact matchOne ha a₁ b₁
  · exact (matchOne hb b₁ a₁).symm
  · obtain ⟨c,hc,lab,e,f,_,hit⟩ := a₁
    obtain ⟨d,_,_,e',f',_,hit'⟩ := b₁
    obtain rfl := two_edges_cell e f e' f'
    have k : C.count c = 2 := by rw [hu.1 c hc,lab]; rfl
    have small := (C.side_bounds c (Or.inr k)).1
    rw [k] at small
    exact Finset.card_le_one.mp (by simpa using small) a hit b hit'

noncomputable def live (P : Puzzle) (C : Cycle) (hm : (marked P C).Nonempty) : Finset C.Idx := by
  classical exact (marked P C).filter (fun p => ∃ i ∈ C.contacts, Slot P C hm p i)

noncomputable def softOnes (P : Puzzle) (C : Cycle) : Finset Cell := by
  classical exact P.cells.filter (fun c => P.label c = .one ∧ C.Soft c)

noncomputable def hardOnes (P : Puzzle) (C : Cycle) : Finset Cell := by
  classical exact P.cells.filter (fun c => P.label c = .one ∧ ¬ C.Soft c)

noncomputable def paired (P : Puzzle) (C : Cycle) : Finset Cell := by
  classical exact (softOnes P C).filter (fun c =>
    (c.1-1,c.2) ∈ softOnes P C ∧ ∃ i, C.OnRay i (.ver c.1 c.2))

/-- A hard 1 is available for a charge unless the preceding cell already
forms a soft pair in the transposed count. -/
noncomputable def roots (P : Puzzle) (C : Cycle) : Finset Cell := by
  classical exact (hardOnes P C).filter (fun c => c.swap ∉ paired P.swap C.swap)

noncomputable def rootHits (P : Puzzle) (C : Cycle) : Finset Cell := by
  classical exact (roots P C).filter (fun c => (C.rays c).Nonempty)

noncomputable def leftHits (C : Cycle) (c : Cell) : Finset C.Idx := by
  classical exact (C.rays c).filter (fun i => C.OnRay i (.ver c.1 c.2))

noncomputable def sharedEdges (P : Puzzle) (C : Cycle) : Finset C.Idx := by
  classical exact (marked P C).filter (fun j => ∃ c ∈ P.cells, ∃ d ∈ P.cells,
    c ≠ d ∧ j ∈ C.old c ∧ j ∈ C.old d)

noncomputable def sharedHor (P : Puzzle) (C : Cycle) : Finset C.Idx := by
  classical exact (sharedEdges P C).filter (fun j => ¬ (C.edge j).vertical)

end Cutoff
