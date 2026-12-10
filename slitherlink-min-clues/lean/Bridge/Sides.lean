import Bridge.Adjacent
import Bridge.CellPath

/-! Sides and corners of a cell in terms of the inside predicate, and the inside predicate
after the sides of one cell have been toggled. -/

namespace Cutoff
open Finset

namespace Cycle
variable (C : Cycle)

theorem mem_edges_hor (x y : ℤ) :
    Edge.hor x y ∈ C.edges ↔ (C.Inside (x, y-1) ↔ ¬ C.Inside (x, y)) := by
  have h := C.inside_up x (y-1)
  rw [sub_add_cancel] at h
  exact h.symm

theorem mem_edges_ver (x y : ℤ) :
    Edge.ver x y ∈ C.edges ↔ (C.Inside (x-1, y) ↔ ¬ C.Inside (x, y)) := by
  have h := C.inside_right (x-1) y
  rw [sub_add_cancel] at h
  exact h.symm

/-- A vertex whose four surrounding cells are on the same side is not on the cycle. -/
theorem vertex_off (vx vy : ℤ)
    (h1 : C.Inside (vx-1, vy-1) ↔ C.Inside (vx, vy-1))
    (h2 : C.Inside (vx-1, vy) ↔ C.Inside (vx, vy))
    (h3 : C.Inside (vx-1, vy-1) ↔ C.Inside (vx-1, vy))
    (h4 : C.Inside (vx, vy-1) ↔ C.Inside (vx, vy)) :
    ∀ i : C.Idx, C.point i ≠ (vx, vy) := by
  intro i hi
  have he : C.edge i ∈ C.edges := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hstep := C.step i
  rw [hi] at hstep
  have a1 : Edge.ver vx (vy-1) ∉ C.edges := by rw [mem_edges_ver]; tauto
  have a2 : Edge.ver vx vy ∉ C.edges := by rw [mem_edges_ver]; tauto
  have a3 : Edge.hor (vx-1) vy ∉ C.edges := by
    rw [mem_edges_hor]; tauto
  have a4 : Edge.hor vx vy ∉ C.edges := by rw [mem_edges_hor]; tauto
  generalize C.edge i = e at he hstep
  generalize C.point (Circle.next i) = q at hstep
  cases e with
  | hor a b =>
    rcases hstep with ⟨h, -⟩ | ⟨-, h⟩ <;> simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact a4 he
    · obtain ⟨rfl, rfl⟩ := h
      rw [add_sub_cancel_right] at a3
      exact a3 he
  | ver a b =>
    rcases hstep with ⟨h, -⟩ | ⟨-, h⟩ <;> simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact a2 he
    · obtain ⟨rfl, rfl⟩ := h
      rw [add_sub_cancel_right] at a1
      exact a1 he

theorem card_symmDiff_mod {α : Type} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Finset.inter_comm B A] at h2
  omega

/-- Toggling the four sides of `p` changes the inside predicate exactly at `p`. -/
theorem inside_of_symmDiff {C C' : Cycle} {p : Cell}
    (h : C'.edges = symmDiff C.edges (Cell.sides p)) (q : Cell) :
    C'.Inside q ↔ (C.Inside q ↔ q ≠ p) := by
  classical
  rw [inside_iff, inside_iff, tally_eq_card, tally_eq_card, h, Nat.odd_iff, Nat.odd_iff]
  have hf : (symmDiff C.edges (Cell.sides p)).filter (ray q)
      = symmDiff (C.edges.filter (ray q)) ((Cell.sides p).filter (ray q)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf, card_symmDiff_mod]
  have hs : ((Cell.sides p).filter (ray q)).card % 2 = if q = p then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    obtain ⟨px, py⟩ := p
    obtain ⟨qx, qy⟩ := q
    simp only [Cell.sides, ray, Prod.mk.injEq]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    split_ifs <;> omega
  split_ifs at hs with hqp
  · subst hqp
    simp only [ne_eq, not_true_eq_false, iff_false]
    omega
  · simp only [ne_eq, hqp, not_false_eq_true, iff_true]
    omega

end Cycle
end Cutoff
