import SumBound.Orientation

namespace Cutoff
open Circle Cycle

private theorem soft_first {C : Cycle} {c : Cell} (s : C.Soft c)
    {i : C.Idx} {r : ℤ} (hr : r = c.1 ∨ r = c.1+1) (ray : C.OnRay i (.ver r c.2)) :
    (C.Top i ∧ (C.point i).2 = c.2) ∨ (C.Bottom i ∧ (C.point i).2 = c.2+1) := by
  obtain ⟨j,hj⟩ := s
  simp only [horizontalSides,Finset.mem_insert,Finset.mem_singleton] at hj
  have used : C.edge j ∈ C.edges := Finset.mem_image.mpr ⟨j, Finset.mem_univ _,rfl⟩
  have aux {z} (e : C.edge j = .hor c.1 z) : ∃ l, C.point l = (r,z) := by
    obtain ⟨u,v⟩ := end_vertices (e ▸ used : Edge.hor c.1 z ∈ C.edges)
    rcases hr with h|h <;> rw [h]; exact u; exact v
  rcases hj with e|e
  · obtain ⟨l,hl⟩ := aux e
    have eq := ray_endpoint ray (Or.inl hl)
    subst l
    obtain ⟨_,a|a⟩ := ray
    · exact Or.inl ⟨a.1,by simpa using congrArg Prod.snd hl⟩
    · rw [hl] at a; simp at a
  · obtain ⟨l,hl⟩ := aux e
    have eq := ray_endpoint ray (Or.inr hl)
    subst l
    obtain ⟨_,a|a⟩ := ray
    · rw [hl] at a; simp at a
    · exact Or.inr ⟨a.1,by simpa using congrArg Prod.snd hl⟩

private theorem pair_hit {P : Puzzle} {C : Cycle} {i : C.Idx} {c d : Cell}
    (a : c ∈ softOnes P C) (b : d ∈ softOnes P C) (ne : c ≠ d)
    (hc : i ∈ C.rays c) (hd : i ∈ C.rays d) :
    ∃ q ∈ paired P C, i ∈ leftHits C q := by
  classical
  obtain ⟨e,he,hr⟩ := vertical_hit (mem_rays.mp hc)
  obtain ⟨f,hf,hs⟩ := vertical_hit (mem_rays.mp hd)
  have extract {c : Cell} {e} (mem : e ∈ verticalSides c) :
      ∃ r, (r = c.1 ∨ r = c.1+1) ∧ e = .ver r c.2 := by
    rcases (show e = .ver c.1 c.2 ∨ e = .ver (c.1+1) c.2 by simpa [verticalSides] using mem) with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨r,rc,rfl⟩ := extract he
  obtain ⟨u,ud,rfl⟩ := extract hf
  have ru := hr.1.trans hs.1.symm
  subst u
  have aa := soft_first (Finset.mem_filter.mp a).2.2 rc hr
  have bb := soft_first (Finset.mem_filter.mp b).2.2 ud hs
  have yy : c.2 = d.2 := by
    rcases aa with x|x <;> rcases bb with y|y <;>
      first | omega | exact (C.top_bottom_ne x.1 y.1).elim | exact (C.top_bottom_ne y.1 x.1).elim
  have xx : c.1 ≠ d.1 := fun eq => ne (Prod.ext eq yy)
  rcases rc with r₁|r₁ <;> rcases ud with r₂|r₂
  · omega
  · refine ⟨c,Finset.mem_filter.mpr ⟨a,?_,i,r₁ ▸ hr⟩,Finset.mem_filter.mpr ⟨hc,r₁ ▸ hr⟩⟩
    have eq : (c.1-1,c.2) = d := Prod.ext (by dsimp; omega) yy
    simpa [eq] using b
  · refine ⟨d,Finset.mem_filter.mpr ⟨b,?_,i,r₂ ▸ hs⟩,Finset.mem_filter.mpr ⟨hd,r₂ ▸ hs⟩⟩
    have eq : (d.1-1,d.2) = c := Prod.ext (by dsimp; omega) yy.symm
    simpa [eq] using a
  · omega

/-- A hard ray can be charged to the lowest hard 1 it hits. If that
cell were paired in the transposed count, the ray would hit the preceding
cell as well: the far endpoint of their common side is not a cycle vertex. -/
private theorem hard_root {P : Puzzle} {C : Cycle} (sol : Solves P C) {c : Cell} {i : C.Idx}
    (hc : c ∈ hardOnes P C) (hit : i ∈ C.rays c) :
    ∃ q ∈ rootHits P C, i ∈ C.rays q := by
  classical
  let candidates := (hardOnes P C).filter (fun d => i ∈ C.rays d)
  have non : candidates.Nonempty := ⟨c,Finset.mem_filter.mpr ⟨hc,hit⟩⟩
  obtain ⟨q,hq,low⟩ := Finset.exists_min_image candidates Prod.snd non
  obtain ⟨x,y⟩ := q
  obtain ⟨hard,rq⟩ := Finset.mem_filter.mp hq
  refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hard,?_⟩,i,rq⟩,rq⟩
  intro pair
  obtain ⟨_,hd,⟨j,jray⟩⟩ := Finset.mem_filter.mp pair
  have hardD : (x,y-1) ∈ hardOnes P C := by
    rw [soft_swap sol] at hd
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hd
    have eq' : d = (x,y-1) := by simpa using congrArg Prod.swap eq
    exact eq' ▸ hd
  change C.swap.OnRay j (.ver y x) at jray
  obtain ⟨e,he,re⟩ := vertical_hit (mem_rays.mp rq)
  obtain ⟨r,rr,rfl⟩ : ∃ r, (r = x ∨ r = x+1) ∧ e = .ver r y := by
    rcases (by simpa [verticalSides] using he : e = .ver x y ∨ e = .ver (x+1) y) with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨member,lab,ns⟩ := Finset.mem_filter.mp hard
  have cnt : (C.old (x,y)).card = 1 := by rw [old_card,sol _ member,lab]; rfl
  obtain ⟨a,oa⟩ := Finset.card_pos.mp (show 0 < (C.old (x,y)).card by omega)
  have used := old_of_edge.mp oa
  rw [sides_split, Finset.mem_union] at used
  have vert := used.resolve_left (fun h => ns ⟨a,h⟩)
  obtain ⟨u,uu,eu⟩ : ∃ u, (u = x ∨ u = x+1) ∧ C.edge a = .ver u y := by
    rcases (by simpa [verticalSides] using vert : C.edge a = .ver x y ∨ C.edge a = .ver (x+1) y) with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  have nu : r ≠ u := by
    rintro rfl
    exact ray_unused re (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eu⟩)
  obtain ⟨z,hz⟩ := (end_vertices (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eu⟩ :
    Edge.ver u y ∈ C.edges)).1
  change C.point z = (u,y) at hz
  have contactAt {p : C.Idx} {v : ℤ} (nv : v = x ∨ v = x+1)
      (hp : C.point p = (v,y)) : p = j := by
    apply ray_endpoint jray
    change (C.point p).swap = (y,x) ∨ (C.point p).swap = (y,x+1)
    rcases nv with rfl|rfl <;> simp [hp]
  have notAt : C.point i ≠ (r,y) := by
    intro eq
    have ij := (contactAt rr eq).trans (contactAt uu hz).symm
    have e := eq.symm.trans ((congrArg C.point ij).trans hz)
    exact nu (congrArg Prod.fst e)
  have lowerRay : C.OnRay i (.ver r (y-1)) := by
    obtain ⟨rx,rt|rb⟩ := re
    · refine ⟨rx,Or.inl ⟨rt.1,?_⟩⟩
      have ny : (C.point i).2 ≠ y := fun eq => notAt (Prod.ext rx.symm eq)
      omega
    · exact ⟨rx,Or.inr ⟨rb.1,by omega⟩⟩
  have hitD : i ∈ C.rays (x,y-1) := mem_rays.mpr ⟨.ver r (y-1),
    by rcases rr with rfl|rfl <;> simp [Cell.sides],lowerRay⟩
  have contra := low (x,y-1) (Finset.mem_filter.mpr ⟨hardD,hitD⟩)
  dsimp at contra; omega

/-- A vertical contact either occupies one marked gap, hits a hard 1, is
between two soft 1s, or is an endpoint of a doubly marked horizontal edge. -/
theorem axis_count {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    C.contacts.card ≤ (live P C (Finset.card_pos.mp (by have := two_marks hu; omega))).card +
      (rootHits P C).card + (paired P C).card + 2*(sharedHor P C).card := by
  classical
  have hm := two_marks hu
  let mn : (marked P C).Nonempty := Finset.card_pos.mp (by omega)
  let slots p := C.contacts.filter (Slot P C mn p)
  let ends (j : C.Idx) : Finset C.Idx := {j,next j}
  let A := (live P C mn).biUnion slots
  let B := (rootHits P C).biUnion C.rays
  let D := (paired P C).biUnion (leftHits C)
  let E := (sharedHor P C).biUnion ends
  have coverage : C.contacts ⊆ A ∪ B ∪ D ∪ E := by
    intro i hi
    simp only [Finset.mem_union]
    by_contra! miss
    obtain ⟨⟨⟨ma, mb⟩, md⟩, me⟩ := miss
    have forbid {p} (hp : p ∈ marked P C) (h : Slot P C mn p i) : False :=
      ma (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,i,hi,h⟩,Finset.mem_filter.mpr ⟨hi,h⟩⟩)
    have soft {c} (h : c ∈ P.cells) (hit : i ∈ C.rays c) : c ∈ softOnes P C := by
      cases lab : P.label c with
      | two =>
        obtain ⟨p,e,f,n⟩ := hit_two_pocket (by rw [hu.1 c h,lab]; rfl) hit
        exact (forbid (mem_marked.mpr ⟨c,h,e⟩) (Or.inr ⟨c,h,lab,e,f,n,hit⟩)).elim
      | one =>
        apply Finset.mem_filter.mpr
        refine ⟨h,lab,?_⟩
        by_contra ns
        exact mb (Finset.mem_biUnion.mpr (hard_root hu.1 (Finset.mem_filter.mpr ⟨h,lab,ns⟩) hit))
    have single {c d} (hc : c ∈ P.cells) (hd : d ∈ P.cells)
        (rc : i ∈ C.rays c) (rd : i ∈ C.rays d) : c = d := by
      by_contra ne
      exact md (Finset.mem_biUnion.mpr (pair_hit (soft hc rc) (soft hd rd) ne rc rd))
    by_cases anyhit : ∃ c ∈ P.cells, i ∈ C.rays c
    · obtain ⟨c,hc,hit⟩ := anyhit
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp (soft hc hit)).2.2
      have old : j ∈ C.old c := old_of_edge.mpr (sides_split c ▸ Finset.mem_union_left _ hj)
      have mark := mem_marked.mpr ⟨c,hc,old⟩
      have inc := C.hit_incident (mem_rays.mp hit) hj
      have hor : ¬ (C.edge j).vertical := by
        simp only [horizontalSides,Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with h|h <;> simp [h,Edge.vertical]
      have only {d} (hd : d ∈ P.cells) (jold : j ∈ C.old d) : c = d := by
        by_contra ne
        exact me (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mark,c,hc,d,hd,ne,old,jold⟩,hor⟩,by simpa [ends] using inc⟩)
      obtain ⟨p,mp,r⟩ := receives_across hm mark inc (by
        intro d hd
        have iff : i ∈ C.rays d ↔ j ∈ C.old d :=
          ⟨fun v => single hc hd hit v ▸ old, fun v => only hd v ▸ hit⟩
        simp [gain,iff])
      exact forbid mp (Or.inl r)
    · obtain ⟨p,mp,r⟩ := receives_empty hm (i := i) (by
        intro c hc
        have n : i ∉ C.rays c := fun h => anyhit ⟨c,hc,h⟩
        simp [gain,bit,n])
      exact forbid mp (Or.inl r)
  have cap {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) (k : ℕ)
      (small : ∀ a ∈ s, (f a).card ≤ k) : (s.biUnion f).card ≤ k*s.card :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum small).trans_eq (by simp [Nat.mul_comm]))
  have a : A.card ≤ (live P C mn).card := by
    apply (cap _ slots 1 _).trans_eq (one_mul _)
    intro p _
    exact Finset.card_le_one.mpr (fun i hi j hj =>
      slot_injective hu (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have b : B.card ≤ (rootHits P C).card := by
    apply (cap _ C.rays 1 _).trans_eq (one_mul _)
    intro c hc
    obtain ⟨h,lab,ns⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    have k : C.count c = 1 := by rw [hu.1 c h,lab]; rfl
    have small := (C.side_bounds c (Or.inl k)).2 ns
    omega
  have d : D.card ≤ (paired P C).card := by
    apply (cap _ (leftHits C) 1 _).trans_eq (one_mul _)
    intro c _
    exact Finset.card_le_one.mpr (fun _ ha _ hb => ray_unique
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have e : E.card ≤ 2*(sharedHor P C).card :=
    cap _ ends 2 (fun _ _ => (Finset.card_insert_le ..).trans (by simp))
  have := Finset.card_le_card coverage
  have := Finset.card_union_le (A ∪ B ∪ D) E
  have := Finset.card_union_le (A ∪ B) D
  have := Finset.card_union_le A B
  omega

end Cutoff
