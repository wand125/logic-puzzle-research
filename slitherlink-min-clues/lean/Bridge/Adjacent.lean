import Cutoff.Model

/-! Adjacent cells lie on opposite sides of a cycle exactly when the cycle uses their
common side. -/

namespace Cutoff
open Finset

namespace Cycle
variable (C : Cycle)

open Classical in
/-- Number of positions of the traversal whose edge satisfies `p`. -/
noncomputable def tally (p : Edge → Prop) : ℕ := ∑ i : C.Idx, if p (C.edge i) then 1 else 0

open Classical in
theorem tally_eq_card (p : Edge → Prop) : C.tally p = (C.edges.filter p).card := by
  unfold tally edges
  rw [Finset.filter_image, Finset.card_image_of_injective _ C.edge_injective]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

open Classical in
theorem tally_add {p q r : Edge → Prop}
    (h : ∀ e, (if r e then 1 else 0 : ℕ) = (if p e then 1 else 0) + (if q e then 1 else 0)) :
    C.tally r = C.tally p + C.tally q := by
  unfold tally
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h _)

open Classical in
theorem tally_single (e : Edge) : C.tally (fun d => d = e) = if e ∈ C.edges then 1 else 0 := by
  unfold tally
  by_cases h : e ∈ C.edges
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    rw [if_pos h]
    simp only [C.edge_injective.eq_iff]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have : C.edge i ≠ e := fun he => h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    simp [this]

/-- The vertical edges crossed by the ray from the centre of `c` to the right. -/
def ray (c : Cell) : Edge → Prop
  | .ver x y => c.1 < x ∧ y = c.2
  | .hor _ _ => False

theorem inside_iff (c : Cell) : C.Inside c ↔ Odd (C.tally (ray c)) := by
  classical
  rw [tally_eq_card]
  unfold Inside
  refine iff_of_eq (congrArg Odd (congrArg Finset.card ?_))
  ext e
  cases e <;> simp [ray]

/-- Edges with exactly one endpoint on the half line `y = b+1`, `x > a`. -/
def cut (a b : ℤ) : Edge → Prop
  | .ver x y => a < x ∧ (y = b ∨ y = b+1)
  | .hor x y => x = a ∧ y = b+1

open Classical in
theorem tally_cut_even (a b : ℤ) : C.tally (cut a b) % 2 = 0 := by
  let f : Vertex → ℕ := fun v => if v.2 = b+1 ∧ a < v.1 then 1 else 0
  have key : ∀ i : C.Idx, (if cut a b (C.edge i) then 1 else 0 : ℕ) % 2
      = (f (C.point i) + f (C.point (Circle.next i))) % 2 := by
    intro i
    have hs := C.step i
    generalize C.point (Circle.next i) = q at hs
    generalize C.point i = p at hs
    generalize C.edge i = e at hs
    cases e with
    | hor x y =>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [f, cut, Edge.start, Edge.finish] <;> split_ifs <;> first | rfl | omega
    | ver x y =>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [f, cut, Edge.start, Edge.finish] <;> split_ifs <;> first | rfl | omega
  have shift : ∑ i : C.Idx, f (C.point (Circle.next i)) = ∑ i : C.Idx, f (C.point i) :=
    Equiv.sum_comp (⟨Circle.next, Circle.prev, Circle.prev_next, Circle.next_prev⟩ : C.Idx ≃ C.Idx)
      (fun i => f (C.point i))
  unfold tally
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => key i), ← Finset.sum_nat_mod,
    Finset.sum_add_distrib, shift]
  omega

theorem tally_ray_right (a b : ℤ) :
    C.tally (ray (a, b)) = C.tally (ray (a+1, b)) + if Edge.ver (a+1) b ∈ C.edges then 1 else 0 := by
  classical
  rw [← tally_single]
  apply tally_add
  intro e
  cases e with
  | hor x y => simp [ray]
  | ver x y =>
    simp only [ray, Edge.ver.injEq]
    split_ifs <;> first | rfl | omega

theorem tally_cut (a b : ℤ) :
    C.tally (cut a b) = C.tally (ray (a, b)) + C.tally (ray (a, b+1))
      + if Edge.hor a (b+1) ∈ C.edges then 1 else 0 := by
  classical
  rw [← tally_single, ← tally_add (r := fun e => ray (a, b) e ∨ ray (a, b+1) e)]
  · apply tally_add
    intro e
    cases e with
    | hor x y =>
      simp only [ray, cut, Edge.hor.injEq, or_self]
      split_ifs <;> simp_all
    | ver x y =>
      simp only [ray, cut]
      split_ifs <;> simp_all <;> omega
  · intro e
    cases e with
    | hor x y => simp [ray]
    | ver x y =>
      simp only [ray]
      split_ifs <;> first | rfl | omega

/-- Horizontally adjacent cells are on opposite sides iff their common side is used. -/
theorem inside_right (a b : ℤ) :
    (C.Inside (a, b) ↔ ¬ C.Inside (a+1, b)) ↔ Edge.ver (a+1) b ∈ C.edges := by
  rw [inside_iff, inside_iff, tally_ray_right, Nat.odd_iff, Nat.odd_iff]
  split_ifs with h <;> simp [h] <;> omega

/-- Vertically adjacent cells are on opposite sides iff their common side is used. -/
theorem inside_up (a b : ℤ) :
    (C.Inside (a, b) ↔ ¬ C.Inside (a, b+1)) ↔ Edge.hor a (b+1) ∈ C.edges := by
  have h := C.tally_cut_even a b
  rw [tally_cut] at h
  rw [inside_iff, inside_iff, Nat.odd_iff, Nat.odd_iff]
  split_ifs at h with hm <;> simp [hm] <;> omega

end Cycle
end Cutoff
