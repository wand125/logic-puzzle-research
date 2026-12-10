import Cutoff.Contacts

namespace Cutoff

open Circle

namespace Cycle

/-- The two extremal contacts on a line determine outward vertical half-lines.
The height of the canonical lower endpoint identifies an edge on a half-line. -/
def OnRay (C : Cycle) (i : C.Idx) : Edge → Prop
  | .hor .. => False
  | .ver x y => x = (C.point i).1 ∧
      ((C.Top i ∧ (C.point i).2 ≤ y) ∨ (C.Bottom i ∧ y < (C.point i).2))

def Hits (C : Cycle) (i : C.Idx) (c : Cell) : Prop := ∃ e ∈ Cell.sides c, C.OnRay i e

noncomputable def rays (C : Cycle) (c : Cell) : Finset C.Idx := by
  classical exact C.contacts.filter (fun i => C.Hits i c)

theorem ray_contact {C : Cycle} {i : C.Idx} {e : Edge} (h : C.OnRay i e) : i ∈ C.contacts := by
  apply mem_contacts.mpr
  cases e with
  | hor => exact False.elim h
  | ver => exact h.2.imp And.left And.left

@[simp] theorem mem_rays {C : Cycle} {c : Cell} {i : C.Idx} : i ∈ C.rays c ↔ C.Hits i c := by
  classical
  rw [rays,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨ray_contact h.choose_spec.2,h⟩⟩

theorem ray_unique {C : Cycle} {i j : C.Idx} {e : Edge} (hi : C.OnRay i e)
    (hj : C.OnRay j e) : i = j := by
  cases e with
  | hor => exact False.elim hi
  | ver x y =>
    obtain ⟨xi,ht|hb⟩ := hi <;> obtain ⟨xj,ht'|hb'⟩ := hj
    all_goals have hx := xi.symm.trans xj
    all_goals first
      | exact C.simple (Prod.ext hx (le_antisymm (ht'.1 i (mem_column.mpr hx))
          (ht.1 j (mem_column.mpr hx.symm))))
      | exact C.simple (Prod.ext hx (le_antisymm (hb.1 j (mem_column.mpr hx.symm))
          (hb'.1 i (mem_column.mpr hx))))
      | have hp := ht.1 j (mem_column.mpr hx.symm); omega
      | have hp := ht'.1 i (mem_column.mpr hx); omega

/-- A cycle vertex at either end of a ray edge can only be its contact. -/
theorem ray_endpoint {C : Cycle} {i j : C.Idx} {x y : ℤ} (h : C.OnRay i (.ver x y))
    (p : C.point j = (x,y) ∨ C.point j = (x,y+1)) : j = i := by
  obtain ⟨hx, ht|hb⟩ := h <;> rcases p with hp|hp
  all_goals have jx : (C.point j).1 = (C.point i).1 := by rw [hp]; exact hx
  all_goals apply C.simple; apply Prod.ext jx
  all_goals first
    | have := ht.1 j (mem_column.mpr jx); rw [hp] at *; dsimp at *; omega
    | have := hb.1 j (mem_column.mpr jx); rw [hp] at *; dsimp at *; omega

theorem ray_unused {C : Cycle} {i : C.Idx} {e : Edge} (h : C.OnRay i e) : e ∉ C.edges := by
  rintro he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
  have hs := C.step j
  rw [hj] at hs
  cases e with
  | hor => exact h
  | ver x y =>
    have hn := next_ne (a := j) (by have := C.long; omega)
    rcases hs with ⟨p,q⟩|⟨q,p⟩
    · exact hn ((ray_endpoint h (Or.inr q)).trans (ray_endpoint h (Or.inl p)).symm)
    · exact hn ((ray_endpoint h (Or.inl q)).trans (ray_endpoint h (Or.inr p)).symm)

def horizontalSides (c : Cell) : Finset Edge := {.hor c.1 c.2, .hor c.1 (c.2+1)}
def verticalSides (c : Cell) : Finset Edge := {.ver c.1 c.2, .ver (c.1+1) c.2}

theorem sides_split (c : Cell) : Cell.sides c = horizontalSides c ∪ verticalSides c := by
  ext; simp [Cell.sides,horizontalSides,verticalSides]; tauto

theorem vertical_hit {C : Cycle} {i : C.Idx} {c : Cell} (h : C.Hits i c) :
    ∃ e ∈ verticalSides c, C.OnRay i e := by
  obtain ⟨e,he,hr⟩ := h
  rw [sides_split,Finset.mem_union] at he
  rcases he with he | he
  · simp only [horizontalSides,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact False.elim hr
  · exact ⟨e,he,hr⟩

theorem ray_side_unique {C : Cycle} {i : C.Idx} {c : Cell} {e e' : Edge}
    (he : e ∈ Cell.sides c) (hr : C.OnRay i e) (he' : e' ∈ Cell.sides c)
    (hr' : C.OnRay i e') : e = e' := by
  simp only [Cell.sides,Finset.mem_insert,Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl
  all_goals first | rfl | exact False.elim hr | exact False.elim hr' |
    have := hr.1; have := hr'.1; omega

/-- Any ray incidence on a cell having a used horizontal side starts at an
endpoint of that side. `j` indexes that horizontal edge in the traversal. -/
theorem hit_incident {C : Cycle} {i j : C.Idx} {c : Cell}
    (h : C.Hits i c) (hj : C.edge j ∈ horizontalSides c) : i = j ∨ i = next j := by
  obtain ⟨e,he,hr⟩ := vertical_hit h
  have hs := C.step j
  simp only [horizontalSides,verticalSides,Finset.mem_insert,Finset.mem_singleton] at he hj
  rcases he with rfl|rfl <;> rcases hj with hj|hj <;> rw [hj] at hs <;>
    rcases hs with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
  all_goals first
    | exact Or.inl (ray_endpoint hr (Or.inl h₁)).symm
    | exact Or.inl (ray_endpoint hr (Or.inr h₁)).symm
    | exact Or.inr (ray_endpoint hr (Or.inl h₂)).symm
    | exact Or.inr (ray_endpoint hr (Or.inr h₂)).symm

theorem ray_card_vertical (C : Cycle) (c : Cell) :
    (C.rays c).card ≤ (verticalSides c \ C.edges).card := by
  classical
  let side (i : C.Idx) := if h : C.Hits i c then (vertical_hit h).choose else Edge.ver 0 0
  have spec {i} (hi : i ∈ C.rays c) : side i ∈ verticalSides c ∧ C.OnRay i (side i) := by
    simp only [side,dif_pos (mem_rays.mp hi)]
    exact (vertical_hit (mem_rays.mp hi)).choose_spec
  exact Finset.card_le_card_of_injOn side (fun i hi =>
    Finset.mem_sdiff.mpr ⟨(spec hi).1,ray_unused (spec hi).2⟩)
    (fun i hi j hj he => ray_unique ((he ▸ (spec hi).2) : C.OnRay i (side j)) (spec hj).2)

private theorem used_endpoint {C : Cycle} {e : Edge} (he : e ∈ C.edges) :
    (∃ i, C.point i = e.start) ∧ (∃ i, C.point i = e.finish) := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  rcases C.step j with ⟨p,q⟩|⟨q,p⟩
  · exact ⟨⟨j,p⟩,⟨_,q⟩⟩
  · exact ⟨⟨_,q⟩,⟨j,p⟩⟩

private theorem both_horizontal_no_hit {C : Cycle} {i : C.Idx} {c : Cell}
    (h₁ : Edge.hor c.1 c.2 ∈ C.edges) (h₂ : Edge.hor c.1 (c.2+1) ∈ C.edges) :
    ¬ C.Hits i c := by
  intro h
  obtain ⟨e,he,hr⟩ := vertical_hit h
  simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · obtain ⟨j,hj⟩ := (used_endpoint h₁).1
    obtain ⟨k,hk⟩ := (used_endpoint h₂).1
    have ee := (ray_endpoint hr (Or.inl hj)).trans (ray_endpoint hr (Or.inr hk)).symm
    have := hj.symm.trans ((congrArg C.point ee).trans hk)
    have := congrArg Prod.snd this
    simp [Edge.start] at this
  · obtain ⟨j,hj⟩ := (used_endpoint h₁).2
    obtain ⟨k,hk⟩ := (used_endpoint h₂).2
    have ee := (ray_endpoint hr (Or.inl hj)).trans (ray_endpoint hr (Or.inr hk)).symm
    have := hj.symm.trans ((congrArg C.point ee).trans hk)
    simp [Edge.finish] at this

def Soft (C : Cycle) (c : Cell) := ∃ j, C.edge j ∈ horizontalSides c

theorem side_bounds (C : Cycle) (c : Cell) (hk : C.count c = 1 ∨ C.count c = 2) :
    (C.rays c).card ≤ (if C.count c = 1 then 2 else 1) ∧
    (¬ C.Soft c → (C.rays c).card + C.count c ≤ 2) := by
  classical
  let h := C.edges ∩ horizontalSides c
  let v := C.edges ∩ verticalSides c
  have hv : (verticalSides c).card = 2 := by simp [verticalSides]
  have hh : (horizontalSides c).card = 2 := by simp [horizontalSides]
  have hd : Disjoint h v := by
    apply Finset.disjoint_left.mpr
    intro e he hev
    have := (Finset.mem_inter.mp he).2
    have := (Finset.mem_inter.mp hev).2
    simp_all [horizontalSides,verticalSides]
    aesop
  have total : C.count c = h.card + v.card := by
    rw [count,sides_split,Finset.inter_union_distrib_left,Finset.card_union_of_disjoint hd]
  have bound := C.ray_card_vertical c
  have comp := Finset.card_sdiff_add_card_inter (verticalSides c) C.edges
  rw [hv,Finset.inter_comm] at comp
  change _ + v.card = 2 at comp
  have small : h.card ≤ 2 := hh ▸ Finset.card_le_card (Finset.inter_subset_right (s₁ := C.edges))
  have full (hf : h.card = 2) : (C.rays c).card = 0 := by
    have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := C.edges)
      (s₂ := horizontalSides c)) (by change _ ≤ h.card; omega)
    have both (e) (he' : e ∈ horizontalSides c) : e ∈ C.edges :=
      (Finset.mem_inter.mp (he.symm ▸ he' : e ∈ C.edges ∩ horizontalSides c)).1
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact both_horizontal_no_hit (both _ (by simp [horizontalSides]))
      (both _ (by simp [horizontalSides])) (mem_rays.mp hi)
  constructor
  · split <;> by_cases hh' : h.card = 2 <;> first | rw [full hh']; omega | omega
  · intro hn
    have empty : h = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he₁,he₂⟩ := Finset.mem_inter.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he₁
      exact hn ⟨j,he₂⟩
    rw [empty, Finset.card_empty] at total
    omega

end Cycle
end Cutoff
