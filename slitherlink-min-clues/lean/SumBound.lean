import SumBound.WallCount
import SumBound.Stripes

namespace Cutoff
open Circle Cycle

@[simp] private theorem marked_swap (P : Puzzle) (C : Cycle) :
    marked P.swap C.swap = marked P C := by
  ext i
  constructor
  · intro h
    obtain ⟨d,hd,ho⟩ := mem_marked.mp h
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    exact mem_marked.mpr ⟨c,hc,old_swap_idx.mp ho⟩
  · intro h
    obtain ⟨c,hc,ho⟩ := mem_marked.mp h
    exact mem_marked.mpr ⟨c.swap,Finset.mem_image.mpr ⟨c,hc,rfl⟩,old_swap_idx.mpr ho⟩

@[simp] private theorem shared_swap (P : Puzzle) (C : Cycle) :
    sharedEdges P.swap C.swap = sharedEdges P C := by
  classical
  ext i
  constructor
  · intro h
    obtain ⟨mt,d,hd,e,he,ne,ed,ee⟩ := Finset.mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨marked_swap P C ▸ mt,a,ha,b,hb,
      fun eq => ne (congrArg Prod.swap eq),old_swap_idx.mp ed,old_swap_idx.mp ee⟩
  · intro h
    obtain ⟨mt,d,hd,e,he,ne,ed,ee⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(marked_swap P C).symm ▸ mt,d.swap,
      Finset.mem_image.mpr ⟨d,hd,rfl⟩,e.swap,Finset.mem_image.mpr ⟨e,he,rfl⟩,
      fun eq => ne (Prod.swap_injective eq),old_swap_idx.mpr ed,old_swap_idx.mpr ee⟩

private theorem split_shared (P : Puzzle) (C : Cycle) :
    (sharedHor P C).card + (sharedHor P.swap C.swap).card = (sharedEdges P C).card := by
  classical
  have eq : sharedHor P.swap C.swap = (sharedEdges P C).filter (fun i => (C.edge i).vertical) := by
    simp only [sharedHor,shared_swap]
    apply Finset.filter_congr
    intro i _
    change (¬(C.edge i).swap.vertical) ↔ (C.edge i).vertical
    cases C.edge i <;> simp [Edge.swap,Edge.vertical]
  rw [eq,sharedHor,Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Number of clues whose value is 1. -/
def oneCount (P : Puzzle) : ℕ := (P.cells.filter (fun c => P.label c = .one)).card

private def ones (P : Puzzle) := P.cells.filter (fun c => P.label c = .one)

private theorem mark_budget {P : Puzzle} {C : Cycle} (sol : Solves P C) :
    (marked P C).card + (sharedEdges P C).card + (ones P).card ≤ 2 * P.size := by
  classical
  let M := marked P C
  let num (j : C.Idx) := (P.cells.filter (fun c => j ∈ C.old c)).card
  have total : ∑ j ∈ M, num j = ∑ c ∈ P.cells, C.count c := by
    simp only [num,← sum_bit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [sum_bit,← old_card]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨mem_marked.mpr ⟨c,hc,h⟩,h⟩⟩
  have each (j : C.Idx) (hj : j ∈ M) : 1 + bit (j ∈ sharedEdges P C) ≤ num j := by
    obtain ⟨c,hc,hj'⟩ := mem_marked.mp hj
    by_cases shared : j ∈ sharedEdges P C
    · obtain ⟨d,hd,e,he,ne,ed,ee⟩ := (Finset.mem_filter.mp shared).2
      have two : 1 < num j := Finset.one_lt_card.mpr
        ⟨d,Finset.mem_filter.mpr ⟨hd,ed⟩,e,Finset.mem_filter.mpr ⟨he,ee⟩,ne⟩
      simp [bit,shared]; omega
    · have pos : 0 < num j := Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hj'⟩⟩
      simp [bit,shared]; omega
  have shared_filter : M.filter (· ∈ sharedEdges P C) = sharedEdges P C := by
    ext j
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,sum_bit,
    shared_filter,total] at sum
  have cells (c) (hc : c ∈ P.cells) : C.count c + bit (P.label c = .one) = 2 := by
    rw [sol c hc]; cases P.label c <;> decide
  have eq := Finset.sum_congr rfl cells
  simp only [Finset.sum_add_distrib,sum_bit,Finset.sum_const,nsmul_eq_mul] at eq
  change M.card + (sharedEdges P C).card + (P.cells.filter _).card ≤ 2*P.cells.card
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_right sum _).trans_eq eq

private theorem split_ones (P : Puzzle) (C : Cycle) :
    (softOnes P C).card + (hardOnes P C).card = (ones P).card := by
  classical
  have s : softOnes P C = (ones P).filter (fun c => C.Soft c) := by ext c; simp [ones,softOnes,and_assoc]
  have h : hardOnes P C = (ones P).filter (fun c => ¬ C.Soft c) := by ext c; simp [ones,hardOnes,and_assoc]
  rw [s,h]
  exact Finset.card_filter_add_card_filter_not _

private theorem swap_puzzle_twice (P : Puzzle) : P.swap.swap = P := by
  cases P
  simp [Puzzle.swap,Finset.image_image,Function.comp_def]

private theorem roots_pairs {P : Puzzle} {C : Cycle} (sol : Solves P C) :
    (roots P C).card + (paired P.swap C.swap).card = (hardOnes P C).card := by
  classical
  have eq : (roots P C).image Prod.swap = softOnes P.swap C.swap \ paired P.swap C.swap := by
    rw [soft_swap sol]
    ext d
    obtain ⟨c,rfl⟩ : ∃ c : Cell, c.swap = d := ⟨d.swap,Prod.swap_swap _⟩
    simp only [Finset.mem_image,Prod.swap_inj,exists_eq_right,Finset.mem_sdiff,roots,Finset.mem_filter]
  have count := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ Prod.swap_injective] at count
  rw [count,Finset.card_sdiff_add_card_eq_card (show paired P.swap C.swap ⊆ softOnes P.swap C.swap
    from Finset.filter_subset _ _),soft_swap sol,Finset.card_image_of_injective _ Prod.swap_injective]

/-- Each 1 costs at most three units and each 2 at most four in the joint count. -/
theorem sum_bound_ones {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    2*(C.width + C.height) + 8 + oneCount P ≤ 4*P.size := by
  classical
  have a := axis_with_walls hu
  have b := axis_with_walls (unique_swap hu)
  rw [contacts_card] at a
  rw [contacts_card,width_swap,marked_swap] at b
  change 2 * (C.height + 1) + 2 ≤ (marked P C).card + (roots P.swap C.swap).card +
    (paired P.swap C.swap).card + 2 * (sharedHor P.swap C.swap).card at b
  have shared := split_shared P C
  have budget := mark_budget hu.1
  have s := roots_pairs hu.1
  have t := roots_pairs (unique_swap hu).1
  rw [swap_puzzle_twice,swap_swap] at t
  have other := congrArg Finset.card (soft_swap (unique_swap hu).1)
  rw [Finset.card_image_of_injective _ Prod.swap_injective,swap_puzzle_twice,swap_swap] at other
  have all1 := split_ones P C
  change 2*(C.width+C.height)+8+(ones P).card ≤ 4*P.size
  omega

theorem sum_bound {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    C.width + C.height + 5 ≤ 2*P.size := by
  have := sum_bound_ones hu
  obtain ⟨c,hc,h⟩ := Stripes.must_have_one hu
  have pos : 0 < oneCount P := Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,h⟩⟩
  omega

theorem eleven_sum_bound {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (hn : P.size ≤ 11) :
    C.width + C.height ≤ 17 ∧ min C.width C.height ≤ 8 := by
  have := sum_bound hu
  omega

theorem eleven_five_ones {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (hn : P.size ≤ 11) (h1 : 5 ≤ oneCount P) :
    C.width + C.height ≤ 15 ∧ min C.width C.height ≤ 7 := by
  have := sum_bound_ones hu
  omega

/-- The only boxes still requiring width 8, together with their clue budgets. -/
theorem width_eight_cases {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (hn : P.size ≤ 11) (hw : 8 ≤ min C.width C.height) :
    P.size = 11 ∧ min C.width C.height = 8 ∧
      ((max C.width C.height = 8 ∧ oneCount P ≤ 4) ∨
       (max C.width C.height = 9 ∧ oneCount P ≤ 2)) := by
  have := sum_bound hu
  have := sum_bound_ones hu
  omega

end Cutoff
