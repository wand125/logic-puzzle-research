import Cutoff.Marks

namespace Cutoff

open Circle Cycle

/-- A marked edge `p` labels the unmarked gap immediately after it. For a
gap ending at marked edge `q`, coordinates 1 through `dist p q` are the
vertices of the gap. Slots 0 and `dist p q + 1` can enter across a mark. -/
private def gapValue (C : Cycle) (p q : C.Idx) (t : ℕ) (c : Cell) :=
  if t = 0 then bit (p ∈ C.old c)
  else if t = dist p q + 1 then bit (q ∈ C.old c) else 0

def Receives (P : Puzzle) (C : Cycle) (hm : (marked P C).Nonempty) (p i : C.Idx) : Prop :=
  let q := following (marked P C) hm p
  ∃ t, t ≤ dist p q + 1 ∧ i = go p t ∧ ∀ c ∈ P.cells, gain C c i = gapValue C p q t c

private theorem go_end {N : ℕ} (p j : Fin N) : go p (dist p j+1) = next j := by
  by_cases h : dist p j + 1 < N
  · simpa using (next_go p (dist p j) h).symm
  · rw [go,dif_neg h]
    apply dist_inj p
    simp [dist_next,h]

private theorem go_arc {N : ℕ} {p : Fin N} {t u : ℕ} (lt : t < u) (le : u ≤ N)
    (ne : go p t ≠ go p u) (j : Fin N) :
    j ∈ arc (go p t) (go p u) ↔ t ≤ dist p j ∧ dist p j < u := by
  have ht := dist_go p (show t < N by omega)
  have hd := dist_lt p j
  rw [mem_arc,dist_rebase p (go p t) j,dist_rebase p (go p t) (go p u),ht]
  by_cases h : u < N
  · rw [dist_go p h]; split_ifs <;> omega
  · have hu : go p u = p := by simp [go,h]
    have hpos : 0 < t := Nat.pos_of_ne_zero (fun z => ne (by rw [z,go_zero,hu]))
    rw [hu,dist_self]; split_ifs <;> omega

private theorem only_end_marks {P : Puzzle} {C : Cycle} (hm : (marked P C).Nonempty)
    {p j : C.Idx} (hj : j ∈ marked P C) (hle : dist p j ≤ dist p (following (marked P C) hm p)) :
    j = p ∨ j = following (marked P C) hm p := by
  by_cases h : j = p
  · exact Or.inl h
  right
  apply dist_inj p
  have hin := dist_pos (Ne.symm h)
  have hmin := following_min (marked P C) hm p hj
  rw [dist_from_next,dist_from_next] at hmin
  split_ifs at hmin <;> omega

/-- At most one contact is assigned to any gap, including a gap consisting
of a single vertex. The length-`N` endpoint represents position zero. -/
theorem receives_inj {P : Puzzle} {C : Cycle} (hm : 1 < (marked P C).card)
    (sep : Separated P C) {p a b : C.Idx} (ha : a ∈ C.contacts) (hb : b ∈ C.contacts)
    (ra : Receives P C (Finset.card_pos.mp (by omega)) p a)
    (rb : Receives P C (Finset.card_pos.mp (by omega)) p b) : a = b := by
  classical
  let sn : (marked P C).Nonempty := Finset.card_pos.mp (by omega)
  let q := following (marked P C) sn p
  let k := dist p q
  have hpq : p ≠ q := (following_ne hm p).symm
  have kp : 0 < k := dist_pos hpq
  have kn : k < C.length := dist_lt .. 
  have conflict (t u : ℕ) (lt : t < u) (le : u ≤ k+1)
      (h₁ : go p t ∈ C.contacts) (h₂ : go p u ∈ C.contacts) (ne : go p t ≠ go p u)
      (v₁ : ∀ c ∈ P.cells, gain C c (go p t) = gapValue C p q t c)
      (v₂ : ∀ c ∈ P.cells, gain C c (go p u) = gapValue C p q u c) : False := by
    obtain ⟨c,hc,hbad⟩ := sep _ h₁ _ h₂ ne
    apply hbad
    let left : Finset C.Idx := if t = 0 ∧ p ∈ C.old c then {p} else ∅
    let right : Finset C.Idx := if u = k+1 ∧ q ∈ C.old c then {q} else ∅
    have left_mem (j : C.Idx) : j ∈ left ↔ t = 0 ∧ p ∈ C.old c ∧ j = p := by
      simp only [left]; split_ifs <;> simp_all
    have right_mem (j : C.Idx) : j ∈ right ↔ u = k+1 ∧ q ∈ C.old c ∧ j = q := by
      simp only [right]; split_ifs <;> simp_all
    have eq : C.old c ∩ arc (go p t) (go p u) = left ∪ right := by
      ext j
      rw [Finset.mem_inter,go_arc lt (by omega) ne,Finset.mem_union,left_mem,right_mem]
      constructor
      · rintro ⟨hj,hl,hr⟩
        have hmark := (mem_marked (P := P) (C := C)).mpr ⟨c,hc,hj⟩
        rcases only_end_marks sn hmark (p := p) (by change dist p j ≤ k; omega) with rfl|hj'
        · simp only [dist_self] at hl
          exact Or.inl ⟨by omega,hj,rfl⟩
        · change j = q at hj'
          subst j
          change k < u at hr
          exact Or.inr ⟨by omega,hj,rfl⟩
      · rintro (⟨rfl,hp,rfl⟩|⟨rfl,hq,rfl⟩)
        · exact ⟨hp,by simp,by simpa using lt⟩
        · exact ⟨hq,by change t ≤ k; omega,by change k < k+1; omega⟩
    have dis : Disjoint left right := Finset.disjoint_left.mpr (fun j hj hk =>
      hpq (((left_mem j).mp hj).2.2.symm.trans ((right_mem j).mp hk).2.2))
    rw [loss,eq,Finset.card_union_of_disjoint dis,v₁ c hc,v₂ c hc]
    have tu : t ≠ k+1 := by omega
    have uz : u ≠ 0 := by omega
    simp only [left,right,gapValue,show dist p q = k from rfl,tu,uz,if_false,bit]
    split_ifs <;> simp_all
  obtain ⟨t,ht,at',vt⟩ := ra
  obtain ⟨u,hu,bu,vu⟩ := rb
  change t ≤ k+1 at ht
  change u ≤ k+1 at hu
  subst a; subst b
  by_contra ne
  rcases lt_trichotomy t u with h|rfl|h
  · exact conflict t u h hu ha hb ne vt vu
  · exact ne rfl
  · exact conflict u t h ht hb ha (Ne.symm ne) vu vt

theorem receives_empty {P : Puzzle} {C : Cycle} (hm : 1 < (marked P C).card)
    {i : C.Idx} (zero : ∀ c ∈ P.cells, gain C c i = 0) :
    ∃ p ∈ marked P C, Receives P C (Finset.card_pos.mp (by omega)) p i := by
  let sn : (marked P C).Nonempty := Finset.card_pos.mp (by omega)
  let p := owner (marked P C) sn (prev i)
  let q := following (marked P C) sn p
  have hp : p ∈ marked P C := owner_mem ..
  have hi : dist p (prev i) < dist p q := mem_arc.mp ((owner_eq_iff hm hp).mp rfl)
  have hn := dist_lt p q
  have he := dist_next p (prev i)
  rw [next_prev,if_pos (by omega)] at he
  refine ⟨p,hp,dist p i,by change dist p i ≤ dist p q + 1; omega, (go_dist ..).symm,?_⟩
  intro c hc
  rw [zero c hc]
  change 0 = gapValue C p q (dist p i) c
  simp [gapValue,show dist p i ≠ 0 by omega,show dist p i ≠ dist p q+1 by omega]

theorem receives_across {P : Puzzle} {C : Cycle} (hm : 1 < (marked P C).card)
    {i j : C.Idx} (hj : j ∈ marked P C) (inc : i = j ∨ i = next j)
    (matchEdge : ∀ c ∈ P.cells, gain C c i = bit (j ∈ C.old c)) :
    ∃ p ∈ marked P C, Receives P C (Finset.card_pos.mp (by omega)) p i := by
  let sn : (marked P C).Nonempty := Finset.card_pos.mp (by omega)
  rcases inc with rfl|rfl
  · refine ⟨i,hj,0,Nat.zero_le _,(go_zero i).symm,?_⟩
    simpa only [gapValue,if_pos rfl] using matchEdge
  · let p := owner (marked P C) sn (prev j)
    have hq : following (marked P C) sn p = j := by
      simpa [p] using following_at_end hm (i := prev j) (by simpa using hj)
    refine ⟨p,owner_mem ..,dist p j+1,by rw [hq],(go_end p j).symm,?_⟩
    simpa only [hq,gapValue,Nat.succ_ne_zero,if_false,if_pos rfl] using matchEdge

end Cutoff
