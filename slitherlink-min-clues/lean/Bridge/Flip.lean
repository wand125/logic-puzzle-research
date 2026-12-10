import Bridge.Sides

/-! The search program's "shape preserving flip" of one cell yields a cycle. -/

namespace Cutoff
open Cell

/-- Number of changes of value around the ring `N, NE, E, SE, S, SW, W, NW`. -/
def ringChanges (n ne e se s sw w nw : Bool) : ℕ :=
  (if n != ne then 1 else 0) + (if ne != e then 1 else 0) + (if e != se then 1 else 0)
  + (if se != s then 1 else 0) + (if s != sw then 1 else 0) + (if sw != w then 1 else 0)
  + (if w != nw then 1 else 0) + (if nw != n then 1 else 0)

/-- The ring around a cell consists of exactly one run of inside cells and one run of
outside cells, and each run contains one of the four edge neighbours. -/
def simpleRing (n ne e se s sw w nw : Bool) : Bool :=
  ringChanges n ne e se s sw w nw == 2 && (n || e || s || w) && !(n && e && s && w)

/-- Edge neighbour across side `j` (sides in the order bottom, right, top, left). -/
def nbr (n e s w : Bool) (j : ℕ) : Bool :=
  if j % 4 = 0 then s else if j % 4 = 1 then e else if j % 4 = 2 then n else w

/-- The three other cells around corner `j` have the value `σ`. -/
def cornerSame (σ n ne e se s sw w nw : Bool) (j : ℕ) : Bool :=
  if j % 4 = 0 then (s == σ && w == σ && sw == σ)
  else if j % 4 = 1 then (s == σ && e == σ && se == σ)
  else if j % 4 = 2 then (e == σ && n == σ && ne == σ)
  else (n == σ && w == σ && nw == σ)

set_option maxRecDepth 100000 in
theorem ring_cases : ∀ σ n ne e se s sw w nw : Bool, simpleRing n ne e se s sw w nw = true →
    ∃ s0 : Fin 4, ∃ k : Fin 4, 1 ≤ k.val ∧
      (∀ t : Fin 4, (nbr n e s w (s0.val + t.val) != σ) = decide (t.val < k.val)) ∧
      (∀ t : Fin 4, k.val < t.val →
        cornerSame σ n ne e se s sw w nw (s0.val + t.val) = true) := by
  decide

open Classical in
/-- The search program's condition for flipping the cell `p` of a region `I`. -/
def SimpleFlip (I : Cell → Prop) (p : Cell) : Prop :=
  simpleRing (decide (I (p.1, p.2+1))) (decide (I (p.1+1, p.2+1))) (decide (I (p.1+1, p.2)))
    (decide (I (p.1+1, p.2-1))) (decide (I (p.1, p.2-1))) (decide (I (p.1-1, p.2-1)))
    (decide (I (p.1-1, p.2))) (decide (I (p.1-1, p.2+1))) = true

namespace Cycle
variable (C : Cycle)

open Classical in
theorem side_mem (x y : ℤ) (j : ℕ) :
    side (x, y) j ∈ C.edges ↔
      (nbr (decide (C.Inside (x, y+1))) (decide (C.Inside (x+1, y))) (decide (C.Inside (x, y-1)))
        (decide (C.Inside (x-1, y))) j != decide (C.Inside (x, y))) = true := by
  have h : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simp only [side, nbr, h, if_true, mem_edges_hor, bne_iff_ne, ne_eq, decide_eq_decide]
    tauto
  · have := C.mem_edges_ver (x+1) y
    rw [add_sub_cancel_right] at this
    simp [side, nbr, h, this, decide_eq_decide]
    tauto
  · have := C.mem_edges_hor x (y+1)
    rw [add_sub_cancel_right] at this
    simp [side, nbr, h, this, decide_eq_decide]
    tauto
  · simp [side, nbr, h, mem_edges_ver, decide_eq_decide]
    tauto

attribute [local irreducible] Cycle.Inside

theorem cornerSame_spec (σ n ne e se s sw w nw : Bool) (j : ℕ) :
    cornerSame σ n ne e se s sw w nw j = true →
      (j % 4 = 0 ∧ s = σ ∧ w = σ ∧ sw = σ) ∨ (j % 4 = 1 ∧ s = σ ∧ e = σ ∧ se = σ) ∨
      (j % 4 = 2 ∧ e = σ ∧ n = σ ∧ ne = σ) ∨ (j % 4 = 3 ∧ n = σ ∧ w = σ ∧ nw = σ) := by
  intro hc
  have h : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [cornerSame, h] at hc <;> simp [h, hc]

theorem corner_eq (x y : ℤ) (j : ℕ) :
    (j % 4 = 0 → corner (x, y) j = (x, y)) ∧ (j % 4 = 1 → corner (x, y) j = (x+1, y)) ∧
    (j % 4 = 2 → corner (x, y) j = (x+1, y+1)) ∧ (j % 4 = 3 → corner (x, y) j = (x, y+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [corner, h]

open Classical in
theorem corner_off (x y : ℤ) (j : ℕ)
    (hc : cornerSame (decide (C.Inside (x, y)))
      (decide (C.Inside (x, y+1))) (decide (C.Inside (x+1, y+1))) (decide (C.Inside (x+1, y)))
      (decide (C.Inside (x+1, y-1))) (decide (C.Inside (x, y-1))) (decide (C.Inside (x-1, y-1)))
      (decide (C.Inside (x-1, y))) (decide (C.Inside (x-1, y+1))) j = true) :
    ∀ i : C.Idx, C.point i ≠ corner (x, y) j := by
  obtain ⟨c0, c1, c2, c3⟩ := corner_eq x y j
  rcases cornerSame_spec _ _ _ _ _ _ _ _ _ j hc with ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ |
    ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ <;> rw [decide_eq_decide] at h1 h2 h3
  · rw [c0 h]
    exact C.vertex_off x y (h3.trans h1.symm) h2 (h3.trans h2.symm) h1
  · rw [c1 h]
    have := C.vertex_off (x+1) y
    rw [add_sub_cancel_right] at this
    exact this (h1.trans h3.symm) h2.symm h1 (h3.trans h2.symm)
  · rw [c2 h]
    have := C.vertex_off (x+1) (y+1)
    rw [add_sub_cancel_right, add_sub_cancel_right] at this
    exact this h1.symm (h2.trans h3.symm) h2.symm (h1.trans h3.symm)
  · rw [c3 h]
    have := C.vertex_off x (y+1)
    rw [add_sub_cancel_right] at this
    exact this h2 (h3.trans h1.symm) (h2.trans h3.symm) h1.symm

/-- A shape preserving flip toggles the four sides of the cell and gives a cycle. -/
theorem flip_simple (p : Cell) (h : SimpleFlip C.Inside p) :
    ∃ C' : Cycle, C'.edges = symmDiff C.edges (Cell.sides p) := by
  classical
  obtain ⟨x, y⟩ := p
  obtain ⟨s0, k, hk1, hA, hB⟩ := ring_cases (decide (C.Inside (x, y))) _ _ _ _ _ _ _ _ h
  refine C.flip_edges (x, y) s0.val k.val hk1 (by omega) ?_ ?_ ?_
  · intro t ht
    have := hA ⟨t, by omega⟩
    rw [side_mem, this]
    simpa using ht
  · intro t ht1 ht2
    have := hA ⟨t, ht2⟩
    rw [side_mem, this]
    simpa using ht1
  · intro t ht1 ht2
    exact C.corner_off x y _ (hB ⟨t, ht2⟩ ht1)

theorem inside_congr {C C' : Cycle} (h : C'.edges = C.edges) (q : Cell) :
    C'.Inside q ↔ C.Inside q := by
  unfold Inside
  rw [h]

/-- Region form: the flipped region is the inside of a cycle different from `C`. -/
theorem flip_inside (p : Cell) (h : SimpleFlip C.Inside p) :
    ∃ C' : Cycle, (∀ q, C'.Inside q ↔ (C.Inside q ↔ q ≠ p)) ∧ C'.edges ≠ C.edges ∧
      C'.edges = symmDiff C.edges (Cell.sides p) := by
  obtain ⟨C', hC'⟩ := C.flip_simple p h
  have hin := inside_of_symmDiff hC'
  refine ⟨C', hin, ?_, hC'⟩
  intro he
  have h1 := inside_congr he p
  have h2 := hin p
  simp only [ne_eq, not_true_eq_false, iff_false] at h2
  tauto

end Cycle
end Cutoff
