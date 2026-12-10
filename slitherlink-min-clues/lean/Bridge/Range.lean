import SumBound

/-! The range of cycles that the exhaustive search has to cover. -/

namespace Cutoff

theorem oneCount_swap (P : Puzzle) : oneCount P.swap = oneCount P := by
  unfold oneCount Puzzle.swap
  rw [Finset.filter_image]
  simp [Finset.card_image_of_injective _ Prod.swap_injective]

@[simp] theorem Cycle.height_swap (C : Cycle) : C.swap.height = C.width := rfl

/-- If a puzzle with at most eleven clues has a unique solution, then the puzzle or its
transpose has a solution whose bounding box has width `W ≤ 8`, height `H` with
`W ≤ H ≤ 17 - W`, and the number of 1-clues is bounded as the search program assumes. -/
theorem search_range {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (hn : P.size ≤ 11) :
    ∃ (P' : Puzzle) (C' : Cycle),
      ((P' = P ∧ C' = C) ∨ (P' = P.swap ∧ C' = C.swap)) ∧
      UniqueSolution P' C' ∧ P'.size = P.size ∧ oneCount P' = oneCount P ∧
      C'.width ≤ C'.height ∧ C'.width ≤ 8 ∧ C'.width + C'.height ≤ 17 ∧
      2*(C'.width + C'.height) + 8 + oneCount P' ≤ 4*P'.size := by
  have h17 := eleven_sum_bound hu hn
  have hs := sum_bound_ones hu
  by_cases hwh : C.width ≤ C.height
  · refine ⟨P, C, Or.inl ⟨rfl, rfl⟩, hu, rfl, rfl, hwh, ?_, h17.1, hs⟩
    omega
  · refine ⟨P.swap, C.swap, Or.inr ⟨rfl, rfl⟩, unique_swap hu, by simp, oneCount_swap P, ?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · simp [oneCount_swap]; omega

end Cutoff
