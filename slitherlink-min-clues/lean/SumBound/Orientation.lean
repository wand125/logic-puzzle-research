import SumBound.Slots

namespace Cutoff
open Circle Cycle

@[simp] theorem old_swap_idx {C : Cycle} {c : Cell} {i : C.Idx} :
    i ∈ C.swap.old c.swap ↔ i ∈ C.old c := by
  refine (old_of_edge (C := C.swap) (i := i) (c := c.swap)).trans (Iff.trans ?_ (old_of_edge (C := C) (c := c) (i := i)).symm)
  change (C.edge i).swap ∈ Cell.sides c.swap ↔ _
  rw [Cell.sides_swap]
  simp only [Finset.mem_image]
  exact ⟨fun ⟨e,he,equal⟩ => (show e = C.edge i by simpa using congrArg Edge.swap equal) ▸ he,
    fun h => ⟨_,h,rfl⟩⟩

private theorem one_soft {C : Cycle} {c : Cell} (one : C.count c = 1) {j : C.Idx}
    (old : j ∈ C.old c) : C.Soft c ↔ ¬(C.edge j).vertical := by
  have card : (C.old c).card ≤ 1 := by rw [old_card,one]
  constructor
  · rintro ⟨i,hi⟩
    have ho := old_of_edge.mpr (sides_split c ▸ Finset.mem_union_left _ hi)
    have eq := Finset.card_le_one.mp card i ho j old
    rw [← eq]
    simp only [horizontalSides,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h <;> simp [h,Edge.vertical]
  · intro h
    refine ⟨j,?_⟩
    have o := old_of_edge.mp old
    rw [sides_split,Finset.mem_union] at o
    rcases o with a|a
    · exact a
    · simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with e|e <;> simp [e,Edge.vertical] at h

private theorem one_soft_swap {C : Cycle} {c : Cell} (one : C.count c = 1) :
    C.swap.Soft c.swap ↔ ¬ C.Soft c := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (C.old c).card by rw [old_card,one]; decide)
  rw [one_soft (by simpa using one : C.swap.count c.swap = 1) (old_swap_idx.mpr hj),one_soft one hj]
  change (¬(C.edge j).swap.vertical) ↔ ¬¬(C.edge j).vertical
  cases C.edge j <;> simp [Edge.swap,Edge.vertical]

theorem soft_swap {P : Puzzle} {C : Cycle} (sol : Solves P C) :
    softOnes P.swap C.swap = (hardOnes P C).image Prod.swap := by
  classical
  ext d
  obtain ⟨c,rfl⟩ : ∃ c : Cell, c.swap = d := ⟨d.swap,Prod.swap_swap _⟩
  simp only [softOnes,hardOnes,Finset.mem_filter,Puzzle.swap,Finset.mem_image,Prod.swap_inj,
    exists_eq_right,Prod.swap_swap]
  by_cases h : c ∈ P.cells ∧ P.label c = .one
  · have one : C.count c = 1 := by rw [sol c h.1,h.2]; rfl
    simp [h.1,h.2,one_soft_swap one]
  · tauto

end Cutoff
