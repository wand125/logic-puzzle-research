import Bridge.Block
import Bridge.Mirror

/-! The inside region fills exactly the bounding box of the cycle, and it has no
checkerboard 2×2 block. -/

namespace Cutoff
open Circle

namespace Cycle
variable (C : Cycle)

theorem tally_zero {p : Edge → Prop} (h : ∀ e ∈ C.edges, ¬ p e) : C.tally p = 0 := by
  unfold tally
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (h _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]

theorem edge_ends {e : Edge} (h : e ∈ C.edges) :
    ∃ j k : C.Idx, C.point j = e.start ∧ C.point k = e.finish := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
  rcases C.step i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨i, next i, h1, h2⟩
  · exact ⟨next i, i, h1, h2⟩

theorem ver_bounds {x y : ℤ} (h : Edge.ver x y ∈ C.edges) :
    C.lo Prod.fst ≤ x ∧ x ≤ C.hi Prod.fst ∧ C.lo Prod.snd ≤ y ∧ y + 1 ≤ C.hi Prod.snd := by
  obtain ⟨j, k, hj, hk⟩ := C.edge_ends h
  have a1 := C.lo_le Prod.fst j
  have a2 := C.le_hi Prod.fst j
  have a3 := C.lo_le Prod.snd j
  have a4 := C.le_hi Prod.snd k
  rw [hj] at a1 a2 a3
  rw [hk] at a4
  exact ⟨a1, a2, a3, a4⟩

theorem hor_bounds {x y : ℤ} (h : Edge.hor x y ∈ C.edges) :
    C.lo Prod.fst ≤ x ∧ x + 1 ≤ C.hi Prod.fst ∧ C.lo Prod.snd ≤ y ∧ y ≤ C.hi Prod.snd := by
  obtain ⟨j, k, hj, hk⟩ := C.edge_ends h
  have a1 := C.lo_le Prod.fst j
  have a2 := C.le_hi Prod.fst k
  have a3 := C.lo_le Prod.snd j
  have a4 := C.le_hi Prod.snd j
  rw [hj] at a1 a3 a4
  rw [hk] at a2
  exact ⟨a1, a2, a3, a4⟩

/-- A cell whose row has no vertical cycle edge is outside. -/
theorem not_inside_row {a b : ℤ} (h : b < C.lo Prod.snd ∨ C.hi Prod.snd ≤ b) :
    ¬ C.Inside (a, b) := by
  rw [inside_iff, C.tally_zero]
  · simp
  · intro e he hr
    cases e with
    | hor x y => exact hr
    | ver x y =>
      obtain ⟨-, rfl⟩ := hr
      have := C.ver_bounds he
      omega

/-- A cell whose column has no horizontal cycle edge is outside. -/
theorem not_inside_col {a : ℤ} (h : a < C.lo Prod.fst ∨ C.hi Prod.fst ≤ a) (b : ℤ) :
    ¬ C.Inside (a, b) := by
  have hstep : ∀ b, C.Inside (a, b) ↔ C.Inside (a, b+1) := by
    intro b
    have h1 := C.inside_up a b
    have h2 : Edge.hor a (b+1) ∉ C.edges := by
      intro he
      have := C.hor_bounds he
      omega
    have t : ∀ A B E : Prop, ((A ↔ ¬B) ↔ E) → ¬E → (A ↔ B) := by intros; tauto
    exact t _ _ _ h1 h2
  have key : ∀ n : ℕ, ∀ b, C.hi Prod.snd ≤ b + n → ¬ C.Inside (a, b) := by
    intro n
    induction n with
    | zero => intro b hb; exact C.not_inside_row (Or.inr (by simpa using hb))
    | succ n ih =>
      intro b hb
      rw [hstep]
      exact ih (b+1) (by push_cast at hb; omega)
  exact key (C.hi Prod.snd - b).toNat b (by omega)

/-- The inside cells lie in the bounding box of the cycle. -/
theorem inside_box {c : Cell} (h : C.Inside c) : c ∈ C.boundingBox := by
  obtain ⟨a, b⟩ := c
  have h1 : ¬ (a < C.lo Prod.fst ∨ C.hi Prod.fst ≤ a) := fun h' => C.not_inside_col h' b h
  have h2 : ¬ (b < C.lo Prod.snd ∨ C.hi Prod.snd ≤ b) := fun h' => C.not_inside_row h' h
  unfold boundingBox
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  simp only
  omega

/-- The two traversal edges at a vertex are different. -/
theorem edge_prev_ne (i : C.Idx) : C.edge (prev i) ≠ C.edge i := by
  intro h
  have h1 := C.edge_injective h
  have h2 := congrArg next h1
  rw [next_prev] at h2
  exact next_ne (by have := C.long; omega) h2.symm

/-- At a leftmost or rightmost vertex there is a vertical cycle edge. -/
theorem ver_at (i : C.Idx)
    (hext : (∀ j : C.Idx, (C.point i).1 ≤ (C.point j).1) ∨ (∀ j : C.Idx, (C.point j).1 ≤ (C.point i).1)) :
    ∃ y, Edge.ver (C.point i).1 y ∈ C.edges := by
  have s1 := C.step i
  have s2 := C.step (prev i)
  rw [next_prev] at s2
  have hne := C.edge_prev_ne i
  have m1 : C.edge i ∈ C.edges := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have m2 : C.edge (prev i) ∈ C.edges := Finset.mem_image.mpr ⟨prev i, Finset.mem_univ _, rfl⟩
  have b1 : (C.point i).1 ≤ (C.point (next i)).1 ∨ (C.point (next i)).1 ≤ (C.point i).1 → True :=
    fun _ => trivial
  have x1 : ((C.point i).1 ≤ (C.point (next i)).1 ∧ (C.point i).1 ≤ (C.point (prev i)).1) ∨
      ((C.point (next i)).1 ≤ (C.point i).1 ∧ (C.point (prev i)).1 ≤ (C.point i).1) := by
    rcases hext with h | h
    · exact Or.inl ⟨h _, h _⟩
    · exact Or.inr ⟨h _, h _⟩
  generalize C.point (next i) = a at s1 x1
  generalize C.point (prev i) = b at s2 x1
  generalize C.point i = p at s1 s2 x1 ⊢
  generalize C.edge i = e at s1 hne m1
  generalize C.edge (prev i) = f at s2 hne m2
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1', b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  cases e with
  | ver x y =>
    refine ⟨y, ?_⟩
    have : x = p1 := by
      rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 <;> omega
    subst this
    exact m1
  | hor x y =>
    cases f with
    | ver x' y' =>
      refine ⟨y', ?_⟩
      have : x' = p1 := by
        rcases s2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 <;> omega
      subst this
      exact m2
    | hor x' y' =>
      exfalso
      apply hne
      rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases s2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 h3 h4 <;>
        simp only at x1 <;> simp only [Edge.hor.injEq] <;> omega

/-- At a lowest or highest vertex there is a horizontal cycle edge. -/
theorem hor_at (i : C.Idx)
    (hext : (∀ j : C.Idx, (C.point i).2 ≤ (C.point j).2) ∨ (∀ j : C.Idx, (C.point j).2 ≤ (C.point i).2)) :
    ∃ x, Edge.hor x (C.point i).2 ∈ C.edges := by
  have s1 := C.step i
  have s2 := C.step (prev i)
  rw [next_prev] at s2
  have hne := C.edge_prev_ne i
  have m1 : C.edge i ∈ C.edges := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have m2 : C.edge (prev i) ∈ C.edges := Finset.mem_image.mpr ⟨prev i, Finset.mem_univ _, rfl⟩
  have x1 : ((C.point i).2 ≤ (C.point (next i)).2 ∧ (C.point i).2 ≤ (C.point (prev i)).2) ∨
      ((C.point (next i)).2 ≤ (C.point i).2 ∧ (C.point (prev i)).2 ≤ (C.point i).2) := by
    rcases hext with h | h
    · exact Or.inl ⟨h _, h _⟩
    · exact Or.inr ⟨h _, h _⟩
  generalize C.point (next i) = a at s1 x1
  generalize C.point (prev i) = b at s2 x1
  generalize C.point i = p at s1 s2 x1 ⊢
  generalize C.edge i = e at s1 hne m1
  generalize C.edge (prev i) = f at s2 hne m2
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1', b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  cases e with
  | hor x y =>
    refine ⟨x, ?_⟩
    have : y = p2 := by
      rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 <;> omega
    subst this
    exact m1
  | ver x y =>
    cases f with
    | hor x' y' =>
      refine ⟨x', ?_⟩
      have : y' = p2 := by
        rcases s2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 <;> omega
      subst this
      exact m2
    | ver x' y' =>
      exfalso
      apply hne
      rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases s2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 h3 h4 <;>
        simp only at x1 <;> simp only [Edge.ver.injEq] <;> omega

/-- The leftmost column of the bounding box contains an inside cell. -/
theorem inside_left : ∃ y, C.Inside (C.lo Prod.fst, y) := by
  obtain ⟨i, hi⟩ := C.lo_attained Prod.fst
  obtain ⟨y, hy⟩ := C.ver_at i (Or.inl fun j => by
    show Prod.fst (C.point i) ≤ _; rw [hi]; exact C.lo_le Prod.fst j)
  have hi' : (C.point i).1 = C.lo Prod.fst := hi
  rw [hi'] at hy
  refine ⟨y, ?_⟩
  have h1 := C.inside_right (C.lo Prod.fst - 1) y
  rw [sub_add_cancel] at h1
  have h2 := C.not_inside_col (a := C.lo Prod.fst - 1) (Or.inl (by omega)) y
  have t : ∀ A B E : Prop, ((A ↔ ¬B) ↔ E) → ¬A → E → B := by intros; tauto
  exact t _ _ _ h1 h2 hy

/-- The rightmost column of the bounding box contains an inside cell. -/
theorem inside_right_col : ∃ y, C.Inside (C.hi Prod.fst - 1, y) := by
  obtain ⟨i, hi⟩ := C.hi_attained Prod.fst
  obtain ⟨y, hy⟩ := C.ver_at i (Or.inr fun j => by
    show _ ≤ Prod.fst (C.point i); rw [hi]; exact C.le_hi Prod.fst j)
  have hi' : (C.point i).1 = C.hi Prod.fst := hi
  rw [hi'] at hy
  refine ⟨y, ?_⟩
  have h1 := C.inside_right (C.hi Prod.fst - 1) y
  rw [sub_add_cancel] at h1
  have h2 := C.not_inside_col (a := C.hi Prod.fst) (Or.inr le_rfl) y
  have t : ∀ A B E : Prop, ((A ↔ ¬B) ↔ E) → ¬B → E → A := by intros; tauto
  exact t _ _ _ h1 h2 hy

/-- The bottom row of the bounding box contains an inside cell. -/
theorem inside_bottom : ∃ x, C.Inside (x, C.lo Prod.snd) := by
  obtain ⟨i, hi⟩ := C.lo_attained Prod.snd
  obtain ⟨x, hx⟩ := C.hor_at i (Or.inl fun j => by
    show Prod.snd (C.point i) ≤ _; rw [hi]; exact C.lo_le Prod.snd j)
  have hi' : (C.point i).2 = C.lo Prod.snd := hi
  rw [hi'] at hx
  refine ⟨x, ?_⟩
  have h1 := C.inside_up x (C.lo Prod.snd - 1)
  rw [sub_add_cancel] at h1
  have h2 := C.not_inside_row (a := x) (b := C.lo Prod.snd - 1) (Or.inl (by omega))
  have t : ∀ A B E : Prop, ((A ↔ ¬B) ↔ E) → ¬A → E → B := by intros; tauto
  exact t _ _ _ h1 h2 hx

/-- The top row of the bounding box contains an inside cell. -/
theorem inside_top : ∃ x, C.Inside (x, C.hi Prod.snd - 1) := by
  obtain ⟨i, hi⟩ := C.hi_attained Prod.snd
  obtain ⟨x, hx⟩ := C.hor_at i (Or.inr fun j => by
    show _ ≤ Prod.snd (C.point i); rw [hi]; exact C.le_hi Prod.snd j)
  have hi' : (C.point i).2 = C.hi Prod.snd := hi
  rw [hi'] at hx
  refine ⟨x, ?_⟩
  have h1 := C.inside_up x (C.hi Prod.snd - 1)
  rw [sub_add_cancel] at h1
  have h2 := C.not_inside_row (a := x) (b := C.hi Prod.snd) (Or.inr le_rfl)
  have t : ∀ A B E : Prop, ((A ↔ ¬B) ↔ E) → ¬B → E → A := by intros; tauto
  exact t _ _ _ h1 h2 hx

/-- No vertex has more than two cycle edges, so the inside region has no 2×2 block in
which the two diagonals lie on opposite sides. -/
theorem no_checkerboard (vx vy : ℤ) :
    ¬ ((C.Inside (vx-1, vy-1) ↔ ¬ C.Inside (vx, vy-1)) ∧ (C.Inside (vx-1, vy) ↔ ¬ C.Inside (vx, vy))
      ∧ (C.Inside (vx, vy-1) ↔ ¬ C.Inside (vx, vy))) := by
  rintro ⟨h1, h2, h3⟩
  have e1 : Edge.ver vx (vy-1) ∈ C.edges := (C.mem_edges_ver vx (vy-1)).mpr h1
  have e2 : Edge.ver vx vy ∈ C.edges := (C.mem_edges_ver vx vy).mpr h2
  have e3 : Edge.hor vx vy ∈ C.edges := (C.mem_edges_hor vx vy).mpr h3
  obtain ⟨j, -, hj, -⟩ := C.edge_ends e2
  have hp : C.point j = (vx, vy) := hj
  have j1 : (Edge.ver vx (vy-1)).Joins (C.point j) (vx, vy-1) := by
    rw [hp]; right; simp [Edge.start, Edge.finish]
  have j2 : (Edge.ver vx vy).Joins (C.point j) (vx, vy+1) := by
    rw [hp]; left; simp [Edge.start, Edge.finish]
  have j3 : (Edge.hor vx vy).Joins (C.point j) (vx+1, vy) := by
    rw [hp]; left; simp [Edge.start, Edge.finish]
  have k1 := C.edge_at_point e1 j1
  have k2 := C.edge_at_point e2 j2
  have k3 := C.edge_at_point e3 j3
  have n12 : Edge.ver vx (vy-1) ≠ Edge.ver vx vy := by simp
  have n13 : Edge.ver vx (vy-1) ≠ Edge.hor vx vy := by simp
  have n23 : Edge.ver vx vy ≠ Edge.hor vx vy := by simp
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;>
    first
      | exact n12 (k1.trans k2.symm)
      | exact n13 (k1.trans k3.symm)
      | exact n23 (k2.trans k3.symm)

end Cycle
end Cutoff
