import Cutoff.Frame
import Cutoff.FirstCount

namespace Cutoff

open Cycle

def marked (P : Puzzle) (C : Cycle) := P.cells.biUnion C.old

@[simp] theorem mem_marked {P : Puzzle} {C : Cycle} {j : C.Idx} :
    j ∈ marked P C ↔ ∃ c ∈ P.cells, j ∈ C.old c := Finset.mem_biUnion

/-- Translation of canonical grid edges. -/
def Edge.shift (d : Vertex) : Edge → Edge
  | .hor x y => .hor (x+d.1) (y+d.2)
  | .ver x y => .ver (x+d.1) (y+d.2)

def Cycle.shift (C : Cycle) (d : Vertex) : Cycle where
  length := C.length
  long := C.long
  point i := C.point i + d
  simple i j h := C.simple (add_right_cancel h)
  edge i := (C.edge i).shift d
  step i := by
    have h := C.step i
    generalize he : C.edge i = e at *
    cases e <;> rcases h with ⟨u,v⟩|⟨v,u⟩ <;> rw [u,v] <;>
      simp [Edge.Joins,Edge.shift,Edge.start,Edge.finish,Prod.ext_iff] <;> omega

private theorem shift_mem (e : Edge) (c d : Cell) :
    e.shift d ∈ Cell.sides (c+d) ↔ e ∈ Cell.sides c := by
  cases e <;> simp [Cell.sides,Edge.shift] <;> omega

theorem Cycle.count_shift (C : Cycle) (c d : Cell) : (C.shift d).count (c+d) = C.count c := by
  rw [← old_card,← old_card]
  apply congrArg Finset.card
  apply Finset.filter_congr
  exact fun i _ => shift_mem (C.edge i) c d

/-- Two explicit squares matching a 1 on either cell incident to an edge. -/
private def FlatPair (e : Edge) : Prop := ∃ U V : Cycle,
  (∃ d, U.count d ≠ V.count d) ∧ ∀ c, e ∈ Cell.sides c → U.count c = 1 ∧ V.count c = 1

private theorem flat_origin : FlatPair (.hor 0 0) := by
  let U := Frame.cycle (-1,0) 3 (by decide)
  let V := Frame.cycle (-1,-3) 3 (by decide)
  refine ⟨U,V,⟨(-1,1),by decide⟩,?_⟩
  rintro ⟨x,y⟩ hc
  simp [Cell.sides] at hc
  rcases hc with ⟨hx,hy⟩|⟨hx,hy⟩
  · subst x; subst y; decide
  · have hy' : y = -1 := by omega
    subst x; subst y; decide

private theorem flat_shift {e : Edge} (h : FlatPair e) (d : Vertex) : FlatPair (e.shift d) := by
  obtain ⟨U,V,⟨p,hp⟩,hs⟩ := h
  refine ⟨U.shift d,V.shift d,⟨p+d,by simpa only [count_shift] using hp⟩,?_⟩
  intro c hc
  obtain ⟨p,rfl⟩ : ∃ p, p+d = c := ⟨c-d,sub_add_cancel ..⟩
  simpa only [count_shift] using hs p ((shift_mem e p d).mp hc)

private theorem flat_swap {e : Edge} (h : FlatPair e) : FlatPair e.swap := by
  obtain ⟨U,V,⟨p,hp⟩,hs⟩ := h
  refine ⟨U.swap,V.swap,⟨p.swap,by simpa using hp⟩,?_⟩
  intro c hc
  obtain ⟨p,rfl⟩ : ∃ p : Cell, p.swap = c := ⟨c.swap,rfl⟩
  rw [Cell.sides_swap,Finset.mem_image] at hc
  obtain ⟨f,hf,eq⟩ := hc
  have hfe : f = e := by simpa using congrArg Edge.swap eq
  simpa using hs p (hfe ▸ hf)

private theorem flat_pair (e : Edge) : FlatPair e := by
  cases e with
  | hor x y => simpa [Edge.shift] using flat_shift flat_origin (x,y)
  | ver x y => simpa [Edge.shift,Edge.swap] using flat_swap (flat_shift flat_origin (y,x))

theorem two_marks {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) : 1 < (marked P C).card := by
  classical
  by_contra! small
  have ⟨j,hj⟩ : ∃ j : C.Idx, ∀ k ∈ marked P C, k = j := by
    by_cases h : (marked P C).Nonempty
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun k hk => Finset.card_le_one.mp small k hk j hj⟩
    · have := C.long
      exact ⟨⟨0,by omega⟩,fun k hk => (h ⟨k,hk⟩).elim⟩
  obtain ⟨U,V,⟨d,hd⟩,flat⟩ := flat_pair (C.edge j)
  have each (c : Cell) (hc : c ∈ P.cells) :
      (P.label c).value = 1 ∧ C.edge j ∈ Cell.sides c := by
    have h := (C.old_card c).trans (hu.1 c hc)
    have pos : 0 < (C.old c).card := by rw [h]; cases P.label c <;> decide
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    have allj (k) (hk : k ∈ C.old c) : k = j := hj k (mem_marked.mpr ⟨c,hc,hk⟩)
    have hone : (C.old c).card ≤ 1 := Finset.card_le_one.mpr (fun k hk l hl => (allj k hk).trans (allj l hl).symm)
    have hj' : j ∈ C.old c := allj i hi ▸ hi
    exact ⟨by omega,(Finset.mem_filter.mp hj').2⟩
  have eu := hu.2 U (fun c hc => ((flat c (each c hc).2).1).trans (each c hc).1.symm)
  have ev := hu.2 V (fun c hc => ((flat c (each c hc).2).2).trans (each c hc).1.symm)
  exact hd (congrArg (fun es : Finset Edge => (es ∩ Cell.sides d).card) (eu.trans ev.symm))

end Cutoff
