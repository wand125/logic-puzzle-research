import Cutoff.Frame
import Cutoff.FirstCount

namespace Cutoff

open Circle Cycle Walk

/-- Closed ray as a set of vertices, including its contact. -/
private def radial (C : Cycle) (i : C.Idx) (p : Vertex) :=
  p.1 = (C.point i).1 ∧ ((C.Top i ∧ (C.point i).2 ≤ p.2) ∨
    (C.Bottom i ∧ p.2 ≤ (C.point i).2))

private theorem radial_unique {C : Cycle} {i j : C.Idx} {p : Vertex}
    (ha : radial C i p) (hc : radial C j p) : i = j := by
  obtain ⟨xi,ht|hb⟩ := ha <;> obtain ⟨xj,ht'|hb'⟩ := hc
  all_goals have hx := xi.symm.trans xj
  all_goals apply C.simple; apply Prod.ext hx
  all_goals first
    | exact le_antisymm (ht'.1 i (mem_column.mpr hx)) (ht.1 j (mem_column.mpr hx.symm))
    | exact le_antisymm (hb.1 j (mem_column.mpr hx.symm)) (hb'.1 i (mem_column.mpr hx))
    | have hp := ht.1 j (mem_column.mpr hx.symm); omega
    | have hp := ht'.1 i (mem_column.mpr hx); omega

private theorem radial_old {C : Cycle} {i j : C.Idx}
    (h : radial C i (C.point j)) : j = i := by
  rcases h with ⟨hx, ⟨hp,hy⟩ | ⟨hp,hy⟩⟩
  · exact C.simple (Prod.ext hx (le_antisymm (hp j (mem_column.mpr hx)) hy))
  · exact C.simple (Prod.ext hx (le_antisymm hy (hp j (mem_column.mpr hx))))

private theorem frame_exists (C : Cycle) (P : Puzzle) :
    ∃ (o : Vertex) (s : ℕ), 0 < s ∧ (∀ i, Frame.Open o s (C.point i)) ∧
      ∀ c ∈ P.cells, ∀ e ∈ Cell.sides c, Frame.Open o s e.start ∧ Frame.Open o s e.finish := by
  let points := Finset.univ.image C.point ∪ P.cells.biUnion (fun c =>
    (Cell.sides c).biUnion (fun e => {e.start,e.finish}))
  let r := 1 + ∑ p ∈ points, (p.1.natAbs + p.2.natAbs)
  refine ⟨(-r,-r), 2*r, by dsimp [r]; omega, ?_⟩
  have bounds (p : Vertex) (hp : p ∈ points) : Frame.Open (-r,-r) (2*r) p := by
    have hh := Finset.single_le_sum (f := fun p : Vertex => p.1.natAbs + p.2.natAbs)
      (fun _ _ => Nat.zero_le _) hp
    have small : p.1.natAbs + p.2.natAbs < r := by dsimp only [r]; simpa only [Nat.lt_one_add_iff] using hh
    change -(r:ℤ) < p.1 ∧ p.1 < -(r:ℤ) + (↑(2*r) : ℤ) ∧ -(r:ℤ) < p.2 ∧ p.2 < -(r:ℤ) + (↑(2*r) : ℤ)
    omega
  constructor
  · intro i
    exact bounds _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  · intro c hc e he
    have inc (v : Vertex) (hv : v ∈ ({e.start,e.finish} : Finset Vertex)) : v ∈ points :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_biUnion.mpr ⟨e,he,hv⟩⟩)
    exact ⟨bounds _ (inc _ (by simp)),bounds _ (inc _ (by simp))⟩

private structure Leg (C : Cycle) (i : C.Idx) (o : Vertex) (s : ℕ) (hs : 0 < s) where
  cap : (Frame.cycle o s hs).Idx
  outward : Walk
  inward : Walk
  from_base : outward.start = C.point i
  to_cap : outward.finish = (Frame.cycle o s hs).point cap
  from_cap : inward.start = (Frame.cycle o s hs).point cap
  to_base : inward.finish = C.point i
  pos : 0 < outward.len ∧ 0 < inward.len
  simple_out : outward.Simple
  simple_in : inward.Simple
  cap_radial : radial C i ((Frame.cycle o s hs).point cap)
  out_verts : ∀ v ∈ outward.verts, radial C i v ∧ Frame.Open o s v
  in_verts : ∀ v ∈ inward.verts, radial C i v ∧ v ≠ C.point i ∧
    (Frame.Open o s v ∨ v = (Frame.cycle o s hs).point cap)
  on_ray : ∀ e ∈ outward.edges, C.OnRay i e
  covers : ∀ e, Frame.Open o s e.start → Frame.Open o s e.finish → C.OnRay i e → e ∈ outward.edges
  same_edges : inward.edges = outward.edges

private theorem leg_exists {C : Cycle} {i : C.Idx} (hi : i ∈ C.contacts)
    {o : Vertex} {s : ℕ} (hs : 0 < s) (hp : Frame.Open o s (C.point i)) :
    Nonempty (Leg C i o s hs) := by
  classical
  let x := (C.point i).1
  let y := (C.point i).2
  let tip := if C.Top i then o.2+(s:ℤ) else o.2
  have coord : C.point i = (x,y) := rfl
  obtain ⟨xl,xr,yb,yt⟩ := hp
  have hc : ∃ k, (Frame.cycle o s hs).point k = (x,tip) := by
    unfold tip; split
    · exact Frame.top_index hs xl xr
    · exact Frame.bottom_index hs xl xr
  obtain ⟨k,hk⟩ := hc
  have cases' : (C.Top i ∧ ¬ C.Bottom i ∧ tip = o.2+s ∧ y < tip) ∨
      (C.Bottom i ∧ ¬ C.Top i ∧ tip = o.2 ∧ tip < y) := by
    rcases mem_contacts.mp hi with h|h
    · exact Or.inl ⟨h,C.top_bottom_ne h,if_pos h,by simpa [tip,h,y] using yt⟩
    · have ht : ¬ C.Top i := fun hh => C.top_bottom_ne hh h
      exact Or.inr ⟨h,ht,if_neg ht,by simpa [tip,ht,y] using yb⟩
  refine ⟨{
    cap := k, outward := vertical x y tip, inward := vertical x tip y,
    from_base := by simp [coord], to_cap := by simp [hk],
    from_cap := by simp [hk], to_base := by simp [coord],
    pos := ?_, simple_out := vertical_simple x y tip, simple_in := vertical_simple x tip y,
    cap_radial := ?_, out_verts := ?_, in_verts := ?_, on_ray := ?_, covers := ?_, same_edges := ?_}⟩
  · change 0 < (tip-y).natAbs ∧ 0 < (y-tip).natAbs
    rcases cases' with h|h <;> omega
  · rw [hk]
    change x = x ∧ ((C.Top i ∧ y ≤ tip) ∨ (C.Bottom i ∧ tip ≤ y))
    rcases cases' with h|h <;> grind
  · intro v hv
    obtain ⟨vx,hv⟩ := mem_vertical_verts.mp hv
    change (v.1 = x ∧ ((C.Top i ∧ y ≤ v.2) ∨ (C.Bottom i ∧ v.2 ≤ y))) ∧ _
    change o.1 < x at xl
    change x < _ at xr
    change o.2 < y at yb
    change y < _ at yt
    unfold Frame.Open
    rcases cases' with h|h <;> grind
  · intro v hv
    obtain ⟨vx,hv⟩ := mem_vertical_verts.mp hv
    rw [hk,coord]
    change (v.1 = x ∧ ((C.Top i ∧ y ≤ v.2) ∨ (C.Bottom i ∧ v.2 ≤ y))) ∧
      v ≠ (x,y) ∧ (Frame.Open o s v ∨ v = (x,tip))
    have xy (z : ℤ) : v = (x,z) ↔ v.2 = z := ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext vx h⟩
    simp only [ne_eq, xy]; unfold Frame.Open
    change o.1 < x at xl
    change x < _ at xr
    change o.2 < y at yb
    change y < _ at yt
    rcases cases' with h|h <;> grind
  · intro e he
    obtain ⟨z,rfl,he⟩ := mem_vertical_edges.mp he
    change x = x ∧ ((C.Top i ∧ y ≤ z) ∨ (C.Bottom i ∧ z < y))
    rcases cases' with h|h <;> grind
  · intro e ea _ hr
    cases e with
    | hor => exact False.elim hr
    | ver u z =>
      obtain ⟨hx,hr⟩ := hr
      apply mem_vertical_edges.mpr
      refine ⟨z,by rw [hx],?_⟩
      change o.1 < u ∧ u < _ ∧ o.2 < z ∧ z < o.2+s at ea
      change (C.Top i ∧ y ≤ z) ∨ (C.Bottom i ∧ z < y) at hr
      rcases cases' with h|h <;> grind
  · ext e
    simp only [mem_vertical_edges,or_comm]

/-- A real grid cycle witnessing the signed clue-count formula for the arc
from `a` to `b`. The proof also supplies an edge outside the old cycle. -/
theorem two_ray_alternative {P : Puzzle} {C : Cycle} {a b : C.Idx}
    (ha : a ∈ C.contacts) (hb : b ∈ C.contacts) (hab : a ≠ b) :
    ∃ D : Cycle, D.edges ≠ C.edges ∧ ∀ c ∈ P.cells,
      D.count c + loss C c a b = C.count c + (gain C c a + gain C c b) := by
  classical
  obtain ⟨o,s,hs,hp,hcell⟩ := frame_exists C P
  let F := Frame.cycle o s hs
  obtain ⟨A⟩ := leg_exists ha hs (hp a)
  obtain ⟨B⟩ := leg_exists hb hs (hp b)
  have hcap : A.cap ≠ B.cap := fun h => hab (radial_unique (h ▸ A.cap_radial) B.cap_radial)
  let keep := C.walkArc b a
  let rim := F.walkArc A.cap B.cap
  have ds {p q : Walk} (h : ∀ v ∈ p.verts, v ∈ q.verts → False) : Disjoint p.verts q.verts :=
    Finset.disjoint_left.mpr (fun _ hv hw => h _ hv hw)
  have ko : Disjoint keep.verts A.outward.verts := by
    apply ds; intro v hv hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (C.walkArc_verts b a ▸ hv)
    have eq := radial_old (A.out_verts _ hu).1
    simp [eq] at hj
  have kr : Disjoint keep.verts rim.verts := by
    apply ds; intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (C.walkArc_verts b a ▸ hv)
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (F.walkArc_verts .. ▸ hw)
    exact Frame.point_outside o hs j (he ▸ hp i)
  have ki : Disjoint keep.verts B.inward.verts := by
    apply ds; intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (C.walkArc_verts b a ▸ hv)
    obtain ⟨hr,hn,_⟩ := B.in_verts _ hw
    exact hn (congrArg C.point (radial_old hr))
  have ro : Disjoint A.outward.verts rim.verts := by
    apply ds; intro v hv hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (F.walkArc_verts .. ▸ hw)
    exact Frame.point_outside o hs j (A.out_verts _ hv).2
  have oi : Disjoint A.outward.verts B.inward.verts := by
    apply ds; intro v hv hw
    exact hab (radial_unique (A.out_verts _ hv).1 (B.in_verts _ hw).1)
  have ri : Disjoint rim.verts B.inward.verts := by
    apply ds; intro v hv hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (F.walkArc_verts .. ▸ hv)
    rcases (B.in_verts _ hw).2.2 with op|eq
    · exact Frame.point_outside o hs j op
    · simp [F.simple eq] at hj
  let p₁ := keep.append A.outward (by simpa [keep] using A.from_base.symm)
  let p₂ := p₁.append rim (by simpa [p₁,rim] using A.to_cap)
  let p := p₂.append B.inward (by simpa [p₂,rim] using B.from_cap.symm)
  have h₁ : p₁.Simple := simple_append _ (C.walkArc_simple b a) A.simple_out ko
  have h₂ : p₂.Simple := simple_append _ h₁ (F.walkArc_simple A.cap B.cap) (by simp [p₁,kr,ro])
  have h₃ : p.Simple := simple_append _ h₂ B.simple_in (by simp [p₂,p₁,ki,oi,ri])
  have closed : p.finish = p.start := by simpa [p,p₂,p₁,keep] using B.to_base
  have long : 3 ≤ p.len := by
    change 3 ≤ dist b a + A.outward.len + dist A.cap B.cap + B.inward.len
    have := A.pos; have := B.pos; have := dist_pos hab.symm; omega
  let D := p.close closed long h₃
  have union : D.edges = keep.edges ∪ A.outward.edges ∪ rim.edges ∪ B.outward.edges := by
    simp [D,p,p₂,p₁,B.same_edges]
  have rim_vertex {e} (he : e ∈ rim.edges) : ¬(Frame.Open o s e.start ∧ Frame.Open o s e.finish) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (F.walkArc_edges .. ▸ he)
    intro ⟨h₁,h₂⟩
    rcases F.step j with h|h
    · exact Frame.point_outside o hs j (h.1 ▸ h₁)
    · exact Frame.point_outside o hs j (h.2 ▸ h₂)
  refine ⟨D,?_,?_⟩
  · have he : F.edge A.cap ∈ rim.edges := by
      rw [show rim = F.walkArc A.cap B.cap from rfl,walkArc_edges]
      exact Finset.mem_image.mpr ⟨_,mem_arc.mpr (by simpa using dist_pos hcap),rfl⟩
    intro eq
    have hC : F.edge A.cap ∈ C.edges := eq ▸ (union ▸ (by simp [he]) : F.edge A.cap ∈ D.edges)
    obtain ⟨j,_,hh⟩ := Finset.mem_image.mp hC
    apply rim_vertex he
    rw [← hh]
    rcases C.step j with ⟨u,v⟩|⟨u,v⟩ <;> exact ⟨u ▸ hp _,v ▸ hp _⟩
  · intro c hc
    let sides := Cell.sides c
    have oldsub : keep.edges ⊆ C.edges := by
      rw [show keep = C.walkArc b a from rfl,walkArc_edges]; exact Finset.image_subset_image (Finset.subset_univ _)
    have ar (T : Leg C a o s hs) : Disjoint keep.edges T.outward.edges :=
      Finset.disjoint_left.mpr (fun _ ho hr => ray_unused (T.on_ray _ hr) (oldsub ho))
    have br : Disjoint keep.edges B.outward.edges :=
      Finset.disjoint_left.mpr (fun _ ho hr => ray_unused (B.on_ray _ hr) (oldsub ho))
    have abr : Disjoint A.outward.edges B.outward.edges :=
      Finset.disjoint_left.mpr (fun _ h₁ h₂ => hab (ray_unique (A.on_ray _ h₁) (B.on_ray _ h₂)))
    have empty : rim.edges ∩ sides = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨r,t⟩ := Finset.mem_inter.mp he
      exact rim_vertex r (hcell c hc e t)
    have rayCount {i} (T : Leg C i o s hs) : (T.outward.edges ∩ sides).card = gain C c i := by
      unfold gain bit
      split_ifs with h
      · obtain ⟨e,he,hr⟩ := mem_rays.mp h
        have ee : T.outward.edges ∩ sides = {e} := by
          ext k
          simp only [Finset.mem_inter,Finset.mem_singleton]
          exact ⟨fun ⟨hk,hs'⟩ => ray_side_unique hs' (T.on_ray k hk) he hr,
            fun eq => eq ▸ ⟨T.covers e (hcell c hc e he).1 (hcell c hc e he).2 hr,he⟩⟩
        simp [ee]
      · apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact h (mem_rays.mpr ⟨e,(Finset.mem_inter.mp he).2,T.on_ray e (Finset.mem_inter.mp he).1⟩)
    have cut : (keep.edges ∩ sides).card + loss C c a b = C.count c := by
      have eq : keep.edges ∩ sides = ((C.old c) \ arc a b).image C.edge := by
        ext e
        simp only [keep,walkArc_edges,Finset.mem_inter,Finset.mem_image,Finset.mem_sdiff,
          Cycle.old,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨⟨i,hi,rfl⟩,he⟩
          exact ⟨i,⟨he,(arc_compl hab i).mp hi⟩,rfl⟩
        · rintro ⟨i,⟨he,hn⟩,rfl⟩
          exact ⟨⟨_,(arc_compl hab i).mpr hn,rfl⟩,he⟩
      rw [eq, Finset.card_image_of_injective _ C.edge_injective, ← C.old_card]
      exact Finset.card_sdiff_add_card_inter ..
    have cardD : D.count c = (keep.edges ∩ sides).card + gain C c a + gain C c b := by
      change (D.edges ∩ sides).card = _
      rw [union,Finset.union_inter_distrib_right,Finset.union_inter_distrib_right,
        Finset.union_inter_distrib_right,empty,Finset.union_empty]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, rayCount A, rayCount B]
      · exact (ar A).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
      · apply Finset.disjoint_union_left.mpr
        exact ⟨br.mono Finset.inter_subset_left Finset.inter_subset_left,
          abr.mono Finset.inter_subset_left Finset.inter_subset_left⟩
    omega

theorem separated_of_unique {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) : Separated P C := by
  intro a ha b hb hab
  obtain ⟨D,hd,hcount⟩ := two_ray_alternative (P := P) ha hb hab
  by_contra! same
  apply hd; apply h.2
  intro c hc
  have := hcount c hc
  have := same c hc
  have := h.1 c hc
  omega

end Cutoff
