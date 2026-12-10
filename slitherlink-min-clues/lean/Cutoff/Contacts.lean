import Cutoff.Model
import Mathlib.Data.Finset.Card

namespace Cutoff

open Circle

/-! Extremal vertices on each integer grid line. -/

private theorem intermediate {N : ℕ} (f : Fin N → ℤ)
    (step : ∀ i, f (next i) ≤ f i + 1) {a b : Fin N} {x : ℤ}
    (ha : f a ≤ x) (hb : x ≤ f b) :
    ∃ i, f i = x ∧ dist a i ≤ dist a b := by
  let s := Finset.univ.filter (fun i => x ≤ f i)
  have hmem (i : Fin N) : i ∈ s ↔ x ≤ f i := by simp [s]
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image s (dist a) ⟨b, (hmem b).2 hb⟩
  refine ⟨i, ?_, hm b ((hmem b).2 hb)⟩
  have hi' := (hmem i).1 hi
  by_cases h : i = a
  · subst i; omega
  have hj := dist_next a (prev i)
  rw [next_prev] at hj
  have hp := dist_pos (Ne.symm h)
  have hj' : dist a (prev i) < dist a i := by split at hj <;> omega
  have hlt : ¬ x ≤ f (prev i) := fun hh => (Nat.not_le_of_gt hj') (hm _ ((hmem _).2 hh))
  have hs := step (prev i)
  rw [next_prev] at hs
  omega

namespace Cycle

def column (C : Cycle) (x : ℤ) : Finset C.Idx :=
  Finset.univ.filter (fun i => (C.point i).1 = x)

@[simp] theorem mem_column {C : Cycle} {x : ℤ} {i : C.Idx} :
    i ∈ C.column x ↔ (C.point i).1 = x := by simp [column]

theorem lo_le (C : Cycle) (f : Vertex → ℤ) (i : C.Idx) : C.lo f ≤ f (C.point i) :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem le_hi (C : Cycle) (f : Vertex → ℤ) (i : C.Idx) : f (C.point i) ≤ C.hi f :=
  Finset.le_max' (C.coords f) (f (C.point i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem lo_attained (C : Cycle) (f : Vertex → ℤ) : ∃ i, f (C.point i) = C.lo f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (C.coords_nonempty f))
  exact ⟨i,hi⟩

theorem hi_attained (C : Cycle) (f : Vertex → ℤ) : ∃ i, f (C.point i) = C.hi f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem _ (C.coords_nonempty f))
  exact ⟨i,hi⟩

private theorem other_neighbour (C : Cycle) (i : C.Idx) : next i ≠ prev i := by
  intro h
  have hh := congrArg Fin.val h
  have := C.long
  unfold next prev at hh
  split at hh <;> split at hh <;> simp_all <;> omega

private theorem same_side_neighbours {e₁ e₂ : Edge} {p q r : Vertex}
    (hq : e₁.Joins p q) (hr : e₂.Joins p r)
    (h : (p.1 < q.1 ∧ p.1 < r.1) ∨ (q.1 < p.1 ∧ r.1 < p.1)) : q = r := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [hq.right_of_lt h₁, hr.right_of_lt h₂]
  · have hq' := hq.symm.right_of_lt h₁
    have hr' := hr.symm.right_of_lt h₂
    have hx := congrArg Prod.fst (hq'.symm.trans hr')
    have hy := congrArg Prod.snd (hq'.symm.trans hr')
    exact Prod.ext (by dsimp at hx; omega) hy

theorem column_two (C : Cycle) {x : ℤ} (hl : C.lo Prod.fst ≤ x) (hh : x ≤ C.hi Prod.fst) :
    1 < (C.column x).card := by
  let f (i : C.Idx) := (C.point i).1
  have step (i : C.Idx) : f (next i) ≤ f i + 1 := (C.step i).x_step.2
  have step' (i : C.Idx) : -f (next i) ≤ -f i + 1 := by
    have : f i ≤ f (next i) + 1 := (C.step i).x_step.1
    omega
  obtain ⟨a,ha⟩ := C.lo_attained Prod.fst
  obtain ⟨b,hb⟩ := C.hi_attained Prod.fst
  obtain ⟨i,hi,_⟩ := intermediate f step (a := a) (b := b) (x := x)
    (by simpa [f,ha] using hl) (by simpa [f,hb] using hh)
  by_contra! small
  have only (j : C.Idx) (hj : f j = x) : j = i :=
    Finset.card_le_one.mp small j (mem_column.mpr hj) i (mem_column.mpr hi)
  have := C.long
  have hn : next i ≠ i := next_ne (by omega)
  have hp : prev i ≠ i := by intro h; apply hn; simpa [h] using (next_prev i)
  have xn : f (next i) ≠ x := fun e => hn (only _ e)
  have xp : f (prev i) ≠ x := fun e => hp (only _ e)
  have ep := (C.step (prev i)).symm
  rw [next_prev] at ep
  have hd : dist (next i) (prev i) < dist (next i) i := by
    rw [dist_from_next i i, dist_self, if_pos rfl]
    have h := dist_next (next i) (prev i)
    rw [next_prev, dist_from_next i i, dist_self, if_pos rfl] at h
    split at h <;> omega
  have no (j : C.Idx) (hj : f j = x) (hj' : dist (next i) j ≤ dist (next i) (prev i)) :
      False := by rw [only j hj] at hj'; omega
  by_cases h₁ : f (next i) < x
  · by_cases h₂ : x < f (prev i)
    · obtain ⟨j,hj,hj'⟩ := intermediate f step (le_of_lt h₁) (le_of_lt h₂)
      exact no j hj hj'
    · exact C.other_neighbour i (C.simple (same_side_neighbours (C.step i) ep
        (Or.inr ⟨by change f _ < f _; omega, by change f _ < f _; omega⟩)))
  · by_cases h₂ : f (prev i) < x
    · obtain ⟨j,hj,hj'⟩ := intermediate (fun j => -f j) step' (a := next i) (b := prev i)
        (x := -x) (by change -f (next i) ≤ -x; omega) (by change -x ≤ -f (prev i); omega)
      exact no j (by change -f j = -x at hj; omega) hj'
    · exact C.other_neighbour i (C.simple (same_side_neighbours (C.step i) ep
        (Or.inl ⟨by change f _ < f _; omega, by change f _ < f _; omega⟩)))

def Top (C : Cycle) (i : C.Idx) : Prop :=
  ∀ j ∈ C.column (C.point i).1, (C.point j).2 ≤ (C.point i).2

def Bottom (C : Cycle) (i : C.Idx) : Prop :=
  ∀ j ∈ C.column (C.point i).1, (C.point i).2 ≤ (C.point j).2

noncomputable def contacts (C : Cycle) : Finset C.Idx := by
  classical exact Finset.univ.filter (fun i => C.Top i ∨ C.Bottom i)

@[simp] theorem mem_contacts {C : Cycle} {i : C.Idx} :
    i ∈ C.contacts ↔ C.Top i ∨ C.Bottom i := by classical simp [contacts]

theorem top_bottom_ne (C : Cycle) {i : C.Idx} (ht : C.Top i) (hb : C.Bottom i) : False := by
  obtain ⟨j,hj,hn⟩ := Finset.exists_mem_ne
    (C.column_two (C.lo_le Prod.fst i) (C.le_hi Prod.fst i)) i
  exact hn (C.simple (Prod.ext (mem_column.mp hj) (le_antisymm (ht j hj) (hb j hj))))

theorem contacts_column (C : Cycle) {x : ℤ} (hl : C.lo Prod.fst ≤ x) (hh : x ≤ C.hi Prod.fst) :
    ((C.column x).filter (· ∈ C.contacts)).card = 2 := by
  classical
  have sn : (C.column x).Nonempty := Finset.card_pos.mp (by have := C.column_two hl hh; omega)
  obtain ⟨t,ht,tm⟩ := Finset.exists_max_image (C.column x) (fun j => (C.point j).2) sn
  obtain ⟨b,hb,bm⟩ := Finset.exists_min_image (C.column x) (fun j => (C.point j).2) sn
  have tx := mem_column.mp ht
  have bx := mem_column.mp hb
  have ttop : C.Top t := by simpa [Top,tx] using tm
  have bbot : C.Bottom b := by simpa [Bottom,bx] using bm
  have htb : t ≠ b := by rintro rfl; exact C.top_bottom_ne ttop bbot
  have he : (C.column x).filter (· ∈ C.contacts) = {t,b} := by
    ext j
    simp only [Finset.mem_filter, mem_contacts, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj,hc⟩
      have jx := mem_column.mp hj
      rcases hc with h | h
      · left; exact C.simple (Prod.ext (jx.trans tx.symm)
          (le_antisymm (tm _ hj) (h t (by simpa [jx] using ht))))
      · right; exact C.simple (Prod.ext (jx.trans bx.symm)
          (le_antisymm (h b (by simpa [jx] using hb)) (bm _ hj)))
    · rintro (rfl|rfl)
      · exact ⟨ht,Or.inl ttop⟩
      · exact ⟨hb,Or.inr bbot⟩
  rw [he]; simp [htb]

theorem contacts_card (C : Cycle) : C.contacts.card = 2 * (C.width + 1) := by
  classical
  let xs := Finset.Icc (C.lo Prod.fst) (C.hi Prod.fst)
  have inside (i : C.Idx) : (C.point i).1 ∈ xs :=
    Finset.mem_Icc.mpr ⟨C.lo_le Prod.fst i, C.le_hi Prod.fst i⟩
  have part := Finset.sum_card_fiberwise_eq_card_filter (s := C.contacts) (t := xs)
    (fun i => (C.point i).1)
  have fiber (x : ℤ) (hx : x ∈ xs) : (C.contacts.filter (fun i => (C.point i).1 = x)).card = 2 := by
    rw [← C.contacts_column (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2]
    congr 1
    ext i
    simp [and_comm]
  have hl : C.lo Prod.fst ≤ C.hi Prod.fst := by
    obtain ⟨i, h⟩ := C.lo_attained Prod.fst
    rw [← h]; exact C.le_hi Prod.fst i
  have xcard : xs.card = C.width + 1 := by simp [xs, Int.card_Icc, width, span]; omega
  rw [Finset.sum_congr rfl fiber] at part
  simpa [inside, xcard, Nat.mul_comm] using part.symm

theorem contacts_many (C : Cycle) : 1 < C.contacts.card := by rw [C.contacts_card]; omega

end Cycle
end Cutoff
