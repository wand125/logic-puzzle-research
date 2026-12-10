import Bridge.Flip

/-! Sequences of flips, and the blocking principle used by the search program. -/

namespace Cutoff

attribute [local irreducible] Cycle.Inside

open Classical in
/-- Number of the four edge neighbours of `c` on the other side of the region boundary. -/
noncomputable def oppCount (I : Cell → Prop) (c : Cell) : ℕ :=
  (if (I (c.1, c.2-1) ↔ ¬ I c) then 1 else 0) + (if (I (c.1, c.2+1) ↔ ¬ I c) then 1 else 0)
  + (if (I (c.1-1, c.2) ↔ ¬ I c) then 1 else 0) + (if (I (c.1+1, c.2) ↔ ¬ I c) then 1 else 0)

/-- The region after flipping the cell `p`. -/
def flipAt (I : Cell → Prop) (p : Cell) : Cell → Prop := fun q => (I q ↔ q ≠ p)

/-- The region after flipping the cells of a list one after another. -/
def flips (I : Cell → Prop) : List Cell → Cell → Prop
  | [] => I
  | p :: ps => flips (flipAt I p) ps

/-- Every flip of the list is shape preserving for the region at that moment. -/
def FlipSeq (I : Cell → Prop) : List Cell → Prop
  | [] => True
  | p :: ps => SimpleFlip I p ∧ FlipSeq (flipAt I p) ps

theorem flips_nodup (I : Cell → Prop) (l : List Cell) (h : l.Nodup) (q : Cell) :
    flips I l q ↔ (I q ↔ q ∉ l) := by
  induction l generalizing I with
  | nil => simp [flips]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp h
    rw [flips, ih _ hps, flipAt, List.mem_cons]
    by_cases hq : q = p
    · subst hq; tauto
    · tauto

namespace Cycle
variable (C : Cycle)

/-- The number of sides of a cell on the cycle, read off the inside region. -/
theorem count_eq_oppCount (c : Cell) : C.count c = oppCount C.Inside c := by
  classical
  obtain ⟨x, y⟩ := c
  have h : C.edges ∩ Cell.sides (x, y) = (Cell.sides (x, y)).filter (· ∈ C.edges) := by
    ext e; simp [Finset.mem_filter, and_comm]
  rw [count, h, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Cell.sides]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  have t : ∀ A B : Prop, (B ↔ ¬A) ↔ (A ↔ ¬B) := by intro A B; tauto
  have e1 := C.mem_edges_hor x y
  have e2 := C.inside_up x y
  have e3 := C.mem_edges_ver x y
  have e4 := C.inside_right x y
  unfold oppCount
  simp only
  have a1 : (C.Inside (x, y-1) ↔ ¬ C.Inside (x, y)) ↔ Edge.hor x y ∈ C.edges := e1.symm
  have a2 : (C.Inside (x, y+1) ↔ ¬ C.Inside (x, y)) ↔ Edge.hor x (y+1) ∈ C.edges :=
    (t _ _).trans e2
  have a3 : (C.Inside (x-1, y) ↔ ¬ C.Inside (x, y)) ↔ Edge.ver x y ∈ C.edges := e3.symm
  have a4 : (C.Inside (x+1, y) ↔ ¬ C.Inside (x, y)) ↔ Edge.ver (x+1) y ∈ C.edges :=
    (t _ _).trans e4
  simp only [a1, a2, a3, a4]
  omega

/-- A cycle is determined by its inside region. -/
theorem edges_eq_of_inside {C C' : Cycle} (h : ∀ q, C'.Inside q ↔ C.Inside q) :
    C'.edges = C.edges := by
  ext e
  cases e with
  | hor x y => rw [mem_edges_hor, mem_edges_hor, h, h]
  | ver x y => rw [mem_edges_ver, mem_edges_ver, h, h]

/-- A sequence of shape preserving flips leads to the inside region of a cycle. -/
theorem flip_seq (l : List Cell) (h : FlipSeq C.Inside l) :
    ∃ C' : Cycle, ∀ q, C'.Inside q ↔ flips C.Inside l q := by
  induction l generalizing C with
  | nil => exact ⟨C, fun q => Iff.rfl⟩
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨C1, hC1, -, -⟩ := C.flip_inside p h1
    have e : C1.Inside = flipAt C.Inside p := funext fun q => propext (hC1 q)
    rw [← e] at h2
    obtain ⟨C', hC'⟩ := ih C1 h2
    refine ⟨C', fun q => ?_⟩
    rw [hC', flips, e]

end Cycle

theorem clue_count {P : Puzzle} {C : Cycle} (h : Solves P C) {c : Cell} (hc : c ∈ P.cells) :
    C.count c = 1 ∨ C.count c = 2 := by
  rw [h c hc]
  cases P.label c <;> simp [Clue.value]

/-- Blocking principle: a different cycle disagrees with the solution at some clue. -/
theorem blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (C' : Cycle)
    (hne : C'.edges ≠ C.edges) : ∃ c ∈ P.cells, C'.count c ≠ C.count c := by
  by_contra hcon
  push_neg at hcon
  apply hne
  apply hu.2
  intro c hc
  rw [hcon c hc, hu.1 c hc]

/-- The statement the search relies on: any nonempty sequence of shape preserving flips of
distinct cells changes the number of boundary sides of some clue cell. -/
theorem flips_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (l : List Cell)
    (hl : l ≠ []) (hn : l.Nodup) (hf : FlipSeq C.Inside l) :
    ∃ c ∈ P.cells, oppCount (flips C.Inside l) c ≠ oppCount C.Inside c ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2) := by
  obtain ⟨C', hC'⟩ := C.flip_seq l hf
  have hne : C'.edges ≠ C.edges := by
    intro he
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hl
    have h1 := Cycle.inside_congr he p
    have h2 := hC' p
    rw [flips_nodup _ l hn] at h2
    have t : ∀ A B D : Prop, (A ↔ B) → (A ↔ (B ↔ ¬D)) → D → False := by intros; tauto
    exact t _ _ _ h1 h2 hp
  obtain ⟨c, hc, hcount⟩ := blocked hu C' hne
  have e : C'.Inside = flips C.Inside l := funext fun q => propext (hC' q)
  rw [Cycle.count_eq_oppCount, Cycle.count_eq_oppCount, e] at hcount
  refine ⟨c, hc, hcount, ?_⟩
  rw [← Cycle.count_eq_oppCount]
  exact clue_count hu.1 hc

end Cutoff
