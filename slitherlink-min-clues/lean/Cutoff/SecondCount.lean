import Cutoff.Gaps
import Cutoff.Detour

namespace Cutoff

open Circle Cycle

private theorem sum_mem {α : Type} [DecidableEq α] {s t : Finset α} (sub : t ⊆ s) :
    (∑ x ∈ s, bit (x ∈ t)) = t.card := by
  rw [sum_bit]
  apply congrArg Finset.card
  ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

/-- Doubled second count. An incidence at a cell with a used horizontal
side costs one unit. An incidence at any other cell costs two. -/
theorem second_count {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    2*C.contacts.card ≤ ∑ c ∈ P.cells, secondBudget (P.label c) := by
  classical
  let S := C.contacts
  let M := marked P C
  have hm : 1 < M.card := two_marks hu
  let mn : M.Nonempty := Finset.card_pos.mp (by omega)
  have sep := separated_of_unique hu
  let assigned (i : C.Idx) := ∃ p ∈ M, Receives P C mn p i
  let G := S.filter assigned
  let refs (j : C.Idx) := P.cells.filter (fun c => j ∈ C.old c)
  let shared := M.filter (fun j => 1 < (refs j).card)
  let wt (c : Cell) : ℕ := if C.Soft c then 1 else 2
  let cost (i : C.Idx) := ∑ c ∈ P.cells, wt c * gain C c i
  let extra (i : C.Idx) := ∑ j ∈ shared, bit (i = j ∨ i = next j)
  have good : G.card ≤ M.card := by
    let target (i : C.Idx) := if h : assigned i then h.choose else i
    have htarget {i} (hi : i ∈ G) : target i ∈ M ∧ Receives P C mn (target i) i := by
      have h : assigned i := (Finset.mem_filter.mp hi).2
      simp only [target,dif_pos h]; exact h.choose_spec
    apply Finset.card_le_card_of_injOn target (fun i hi => (htarget hi).1)
    intro a ha b hb eq
    exact receives_inj hm sep (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (eq ▸ (htarget ha).2) (htarget hb).2
  have localCharge (i) (hi : i ∈ S) : 2 ≤ 2*bit (assigned i) + cost i + extra i := by
    by_cases goodi : assigned i
    · simp [bit,goodi]; omega
    simp only [bit,if_neg goodi,Nat.mul_zero,Nat.zero_add]
    let hits := P.cells.filter (fun c => i ∈ C.rays c)
    have count_le : hits.card ≤ cost i := by
      change (P.cells.filter _).card ≤ _
      rw [← sum_bit]
      apply Finset.sum_le_sum
      intro c _
      simp only [gain,wt,bit]
      split_ifs <;> decide
    have unit (c) (hc : c ∈ hits) : wt c ≤ cost i := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hc
      have one : gain C c i = 1 := by simp [gain,bit,h₂]
      simpa only [one,Nat.mul_one] using Finset.single_le_sum
        (f := fun d => wt d * gain C d i) (fun _ _ => Nat.zero_le _) h₁
    by_cases big : 2 ≤ hits.card
    · omega
    by_cases nonempty : hits.Nonempty
    · obtain ⟨c,hc⟩ := nonempty
      have hcP := (Finset.mem_filter.mp hc).1
      have hcr := (Finset.mem_filter.mp hc).2
      have wle := unit c hc
      by_cases soft : C.Soft c
      · have one : wt c = 1 := if_pos soft
        obtain ⟨j,hj⟩ := soft
        have hjo : j ∈ C.old c := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,sides_split c ▸ Finset.mem_union_left _ hj⟩
        have hjm : j ∈ M := mem_marked.mpr ⟨c,hcP,hjo⟩
        have hjr : c ∈ refs j := Finset.mem_filter.mpr ⟨hcP,hjo⟩
        have inc := C.hit_incident (mem_rays.mp hcr) hj
        by_cases sh : j ∈ shared
        · have b1 : bit (i = j ∨ i = next j) = 1 := if_pos inc
          have credit := Finset.single_le_sum (f := fun j => bit (i = j ∨ i = next j))
            (fun _ _ => Nat.zero_le _) sh
          change bit _ ≤ extra i at credit
          omega
        · exfalso
          apply goodi
          apply receives_across hm hjm inc
          intro d hd
          have small : (refs j).card ≤ 1 := by
            by_contra! large
            exact sh (Finset.mem_filter.mpr ⟨hjm,large⟩)
          have iff : i ∈ C.rays d ↔ j ∈ C.old d := by
            constructor
            · intro h
              have he := (Finset.card_le_one (s := hits)).mp (by omega) d
                (Finset.mem_filter.mpr ⟨hd,h⟩) c hc
              exact he ▸ hjo
            · intro h
              have he := Finset.card_le_one.mp small d (Finset.mem_filter.mpr ⟨hd,h⟩) c hjr
              exact he ▸ hcr
          simp only [gain,iff]
      · have : wt c = 2 := if_neg soft
        omega
    · exfalso
      apply goodi
      apply receives_empty hm
      intro c hc
      have hn : i ∉ C.rays c := fun h => nonempty ⟨c,Finset.mem_filter.mpr ⟨hc,h⟩⟩
      simp [gain,bit,hn]
  have totalCharge : 2*S.card ≤ 2*G.card + (∑ i ∈ S, cost i) + ∑ i ∈ S, extra i := by
    have hg : (∑ i ∈ S, bit (assigned i)) = G.card := sum_bit S assigned
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm S.card 2,Finset.sum_add_distrib,
      ← Finset.mul_sum,hg] using Finset.sum_le_sum localCharge
  -- Each shared edge can be charged at its two endpoints.
  have sharedCharge : (∑ i ∈ S, extra i) ≤ 2*shared.card := by
    unfold extra
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ shared, 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [sum_bit]
        have sub : S.filter (fun i => i = j ∨ i = next j) ⊆ {j,next j} := by
          intro i hi
          simpa only [Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_filter.mp hi).2
        exact (Finset.card_le_card sub).trans (Finset.card_insert_le .. |>.trans (by simp))
      _ = _ := by simp [Nat.mul_comm]
  -- Distinct marks plus copies charged for sharing fit in the old incidences.
  have refs_sum : (∑ j ∈ M, (refs j).card) = ∑ c ∈ P.cells, C.count c := by
    simp only [refs,← sum_bit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [← C.old_card]
    exact sum_mem (fun j hj => mem_marked.mpr ⟨c,hc,hj⟩)
  have markCharge : M.card + shared.card ≤ ∑ c ∈ P.cells, C.count c := by
    have each (j) (hj : j ∈ M) : 1 + bit (1 < (refs j).card) ≤ (refs j).card := by
      obtain ⟨c,hc,hr⟩ := mem_marked.mp hj
      have pos : 0 < (refs j).card := Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hr⟩⟩
      unfold bit; split <;> omega
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,sum_bit,refs_sum]
      using Finset.sum_le_sum each
  have rayCharge : (∑ i ∈ S, cost i) = ∑ c ∈ P.cells, wt c * (C.rays c).card := by
    unfold cost; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.mul_sum]
    have sub : C.rays c ⊆ S := fun i hi => ray_contact (mem_rays.mp hi).choose_spec.2
    exact congrArg (wt c * ·) (sum_mem sub)
  have budget : 2 * (∑ c ∈ P.cells, C.count c) + (∑ i ∈ S, cost i) ≤
      ∑ c ∈ P.cells, secondBudget (P.label c) := by
    rw [rayCharge,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c hc
    have hs := hu.1 c hc
    have hk : C.count c = 1 ∨ C.count c = 2 := by rw [hs]; cases P.label c <;> decide
    have hb := C.side_bounds c hk
    by_cases soft : C.Soft c
    · cases eq : P.label c <;> simp [eq,Clue.value] at hs <;>
        simp [hs] at hb <;> simp [wt,soft,secondBudget] <;> omega
    · have := hb.2 soft
      cases eq : P.label c <;> simp [eq,Clue.value] at hs <;>
        simp [wt,soft,secondBudget] <;> omega
  change 2*S.card ≤ _
  omega

end Cutoff
