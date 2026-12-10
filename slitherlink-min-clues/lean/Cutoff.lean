import Cutoff.SecondCount

/-! Bounding-box cutoff for Slitherlink with 1-clues and 2-clues on the
infinite square grid. -/

namespace Cutoff

theorem width_cutoff {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) :
    6 * (C.width + 1) ≤ 7 * P.size := by
  have h₁ := first_count h.1 (separated_of_unique h)
  have h₂ := second_count h
  have seven (c : Cell) : firstBudget (P.label c) + secondBudget (P.label c) = 7 := by
    cases P.label c <;> rfl
  have total : (∑ c ∈ P.cells, firstBudget (P.label c)) +
      (∑ c ∈ P.cells, secondBudget (P.label c)) = 7 * P.size := by
    rw [← Finset.sum_add_distrib]
    simp [seven, Puzzle.size, Nat.mul_comm]
  rw [C.contacts_card] at h₁ h₂
  omega

/-- The two spans are measured in cells between extremal vertex lines. -/
theorem bounding_box_cutoff {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) :
    6 * (max C.width C.height + 1) ≤ 7 * P.size := by
  have hw := width_cutoff h
  have hh := width_cutoff (unique_swap h)
  rw [Cycle.width_swap,Puzzle.size_swap] at hh
  omega

theorem cutoff_eleven {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) (hn : P.size ≤ 11) :
    max C.width C.height ≤ 11 := by
  have := bounding_box_cutoff h
  omega

end Cutoff
