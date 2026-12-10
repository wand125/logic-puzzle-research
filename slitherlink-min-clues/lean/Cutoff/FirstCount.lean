import Cutoff.Rays
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Cutoff

open Circle Cycle
open scoped BigOperators

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem sum_bit {α} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, bit (p i)) = (s.filter p).card := by
  simp [bit]

noncomputable def gain (C : Cycle) (c : Cell) (i : C.Idx) : ℕ := bit (i ∈ C.rays c)

def loss (C : Cycle) (c : Cell) (i j : C.Idx) := (C.old c ∩ arc i j).card

/-- Each possible two-ray splice must change a clue. -/
def Separated (P : Puzzle) (C : Cycle) : Prop :=
  ∀ i ∈ C.contacts, ∀ j ∈ C.contacts, i ≠ j →
    ∃ c ∈ P.cells, loss C c i j ≠ gain C c i + gain C c j

def firstBudget (k : Clue) : ℕ := match k with | .one => 3 | .two => 2
def secondBudget (k : Clue) : ℕ := match k with | .one => 4 | .two => 5

/-- The coarser first estimate that suffices for the cutoff. For every
1-clue we allow three changes, for every 2-clue two. -/
theorem first_count {P : Puzzle} {C : Cycle} (sol : Solves P C) (sep : Separated P C) :
    C.contacts.card ≤ ∑ c ∈ P.cells, firstBudget (P.label c) := by
  classical
  let S := C.contacts
  have many : 1 < S.card := C.contacts_many
  let sn : S.Nonempty := Finset.card_pos.mp (by omega)
  let F := following S sn
  let O := owner S sn
  let L (c : Cell) (i : C.Idx) := loss C c i (F i)
  let G (c : Cell) (i : C.Idx) := gain C c i + gain C c (F i)
  let bad (c : Cell) := S.filter (fun i => L c i ≠ G c i)
  have cover : S ⊆ P.cells.biUnion bad := by
    intro i hi
    obtain ⟨c,hc,hm⟩ := sep i hi (F i) (following_mem ..) (following_ne many i).symm
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hi,hm⟩⟩
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro c hc
  have hsol := sol c hc
  have hk : C.count c = 1 ∨ C.count c = 2 := by rw [hsol]; cases P.label c <;> decide
  have hbounds := C.side_bounds c hk
  have rays_sub : C.rays c ⊆ S := by intro i hi; exact ray_contact (mem_rays.mp hi).choose_spec.2
  have sumL : ∑ i ∈ S, L c i = C.count c := by
    rw [← C.old_card,Finset.card_eq_sum_card_fiberwise (f := O) (t := S)
      (s := C.old c) (fun i _ => owner_mem ..)]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, F,O, owner_eq_iff many hi]
  have single : ∑ i ∈ S, gain C c i = (C.rays c).card := by
    unfold gain
    rw [sum_bit]
    congr 1
    ext j; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨rays_sub h,h⟩⟩
  have perm : ∑ i ∈ S, gain C c (F i) = ∑ i ∈ S, gain C c i := by
    apply Finset.sum_bij (fun i _ => F i) (fun _ _ => following_mem ..)
      (fun _ h _ h' eq => following_inj many h h' eq)
    · intro i hi
      refine ⟨O (prev i), owner_mem .., ?_⟩
      have he := following_at_end many (i := prev i) (by simpa using hi)
      simpa [F,O] using he
    · exact fun _ _ => rfl
  have sumG : ∑ i ∈ S, G c i = 2 * (C.rays c).card := by
    simp only [G,Finset.sum_add_distrib,perm,single]; omega
  let cancel := ∑ i ∈ S, min (L c i) (G c i)
  have charge : (bad c).card + 2 * cancel ≤ C.count c + 2 * (C.rays c).card := by
    have localBound (i : C.Idx) : bit (L c i ≠ G c i) + 2 * min (L c i) (G c i) ≤ L c i + G c i := by
      unfold bit; split_ifs <;> omega
    have hh := Finset.sum_le_sum (s := S) (fun i _ => localBound i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_bit, sumL, sumG] using hh
  have saved (soft : C.Soft c) (nonempty : (C.rays c).Nonempty) : 0 < cancel := by
    obtain ⟨i,hi⟩ := nonempty
    obtain ⟨j,hj⟩ := soft
    have ho : j ∈ C.old c := by
      simp only [Cycle.old,Finset.mem_filter,Finset.mem_univ,true_and,Cycle.sides_split]
      exact Finset.mem_union_left _ hj
    have hjS : O j ∈ S := owner_mem ..
    have hl : 0 < L c (O j) := Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr
      ⟨ho,(owner_eq_iff many hjS).mp rfl⟩⟩
    have hg : 0 < G c (O j) := by
      have h1 : gain C c i = 1 := by simp [gain,bit,hi]
      rcases C.hit_incident (mem_rays.mp hi) hj with rfl|rfl
      · have he : O i = i := owner_self sn (rays_sub hi)
        simp [G,he,h1]
      · have he : F (O j) = next j := following_at_end many (rays_sub hi)
        simp [G,he,h1]
    exact lt_of_lt_of_le (lt_min hl hg) (Finset.single_le_sum (f := fun i => min (L c i) (G c i))
      (fun _ _ => Nat.zero_le _) hjS)
  by_cases soft : C.Soft c
  · by_cases nonempty : 0 < (C.rays c).card
    · have := saved soft (Finset.card_pos.mp nonempty)
      cases e : P.label c <;> simp [e,Clue.value] at hsol <;>
        simp [hsol] at hbounds <;> simp [firstBudget] <;> omega
    · cases e : P.label c <;> simp [e,Clue.value] at hsol <;> simp [firstBudget] <;> omega
  · have := hbounds.2 soft
    cases e : P.label c <;> simp [e,Clue.value] at hsol <;> simp [firstBudget] <;> omega

end Cutoff
