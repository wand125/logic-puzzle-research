import SumBound.Geometry

namespace Cutoff
open Cycle Walk

namespace Stripes

private def horiz (y a b : ℤ) : Walk where
  len := (b-a).natAbs
  point i := (if a ≤ b then a+i else a-i, y)
  edge i := .hor (if a ≤ b then a+i else a-i-1) y
  step i _ := by unfold Edge.Joins; split_ifs <;> simp [Edge.start,Edge.finish] <;> omega

@[simp] private theorem hstart (y a b : ℤ) : (horiz y a b).start = (a,y) := by simp [horiz,start]
@[simp] private theorem hfinish (y a b : ℤ) : (horiz y a b).finish = (b,y) := by
  simp only [horiz,finish,Prod.mk.injEq,and_true]; split <;> omega

private theorem hverts {v : Vertex} {y a b : ℤ} : v ∈ (horiz y a b).verts ↔
    v.2 = y ∧ ((a ≤ v.1 ∧ v.1 < b) ∨ (b < v.1 ∧ v.1 ≤ a)) := by
  obtain ⟨x,z⟩ := v
  simp only [verts,horiz,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,hx,rfl⟩; split at hx <;> omega
  · rintro ⟨rfl,h|h⟩
    · exact ⟨(x-a).toNat,by omega,by rw [if_pos (by omega)]; omega,rfl⟩
    · exact ⟨(a-x).toNat,by omega,by rw [if_neg (by omega)]; omega,rfl⟩

private theorem hedges {e : Edge} {y a b : ℤ} : e ∈ (horiz y a b).edges ↔
    ∃ x, e = .hor x y ∧ ((a ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < a)) := by
  simp only [Walk.edges,horiz,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; split <;> exact ⟨_,rfl,by omega⟩
  · rintro ⟨x,rfl,h|h⟩
    · exact ⟨(x-a).toNat,by omega,by rw [if_pos (by omega)]; congr 1; omega⟩
    · exact ⟨(a-x-1).toNat,by omega,by rw [if_neg (by omega)]; congr 1; omega⟩

private theorem hsimple (y a b : ℤ) : (horiz y a b).Simple := by
  intro i _ j _ eq
  change (_,_) = (_,_) at eq
  have v := congrArg Prod.fst eq
  change (if a ≤ b then a+i else a-i) = (if a ≤ b then a+j else a-j) at v
  split at v <;> omega

private theorem row (a b y : ℤ) : ∃ p : Walk,
    p.start = (a,y) ∧ p.finish = (b,y+1) ∧ p.Simple ∧
    (∀ v ∈ p.verts, v.2 = y ∧ min a b ≤ v.1 ∧ v.1 ≤ max a b) ∧
    (∀ x, min a b ≤ x → x < max a b → Edge.hor x y ∈ p.edges) ∧
    (∀ x z, Edge.ver x z ∈ p.edges → x = b) := by
  let h := horiz y a b
  let v := vertical b y (y+1)
  let w := h.append v (by simp [h,v])
  have d : Disjoint h.verts v.verts := by
    apply Finset.disjoint_left.mpr
    intro t ht vt
    obtain ⟨_,m⟩ := hverts.mp ht
    obtain ⟨eq,_⟩ := mem_vertical_verts.mp vt
    omega
  refine ⟨w,by simp [w,h],by simp [w,v], simple_append _ (hsimple y a b) (vertical_simple b y (y+1)) d,?_,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp (verts_append .. ▸ ht) with th|tv
    · obtain ⟨ht,ran⟩ := hverts.mp th
      exact ⟨ht,by omega,by omega⟩
    · obtain ⟨hx,ran⟩ := mem_vertical_verts.mp tv
      exact ⟨by omega,by omega,by omega⟩
  · intro x lo hi
    apply (edges_append ..).symm ▸ Finset.mem_union_left _
    exact hedges.mpr ⟨x,rfl,by omega⟩
  · intro x z hh
    rcases Finset.mem_union.mp (edges_append .. ▸ hh) with th|tv
    · obtain ⟨_,no,_⟩ := hedges.mp th; contradiction
    · obtain ⟨_,eq,_⟩ := mem_vertical_edges.mp tv
      exact (Edge.ver.inj eq).1

/-- A pair of rows returns to the left endpoint. The half-open vertex
range lets successive pairs concatenate without a repeated vertex. -/
private theorem raster (a b y : ℤ) (ab : a < b) (k : ℕ) : ∃ p : Walk,
    p.start = (a,y) ∧ p.finish = (a,y+2*k) ∧ p.Simple ∧
    (∀ v ∈ p.verts, y ≤ v.2 ∧ v.2 < y+2*k ∧ a ≤ v.1 ∧ v.1 ≤ b) ∧
    (∀ x z, a ≤ x → x < b → y ≤ z → z < y+2*k → Edge.hor x z ∈ p.edges) ∧
    (∀ x z, Edge.ver x z ∈ p.edges → x = a ∨ x = b) := by
  induction k with
  | zero =>
    refine ⟨horiz y a a,by simp,by simp,hsimple y a a,?_,?_,?_⟩
    · intro v hv; obtain ⟨_,no⟩ := hverts.mp hv; omega
    · intros; omega
    · intro x z hv; obtain ⟨_,no,_⟩ := hedges.mp hv; contradiction
  | succ k ih =>
    obtain ⟨p,ps,pf,pS,pv,ph,pe⟩ := ih
    let z := y+2*(k:ℤ)
    obtain ⟨q,qs,qf,qS,qv,qh,qe⟩ := row a b z
    obtain ⟨r,rs,rf,rS,rv,rh,re⟩ := row b a (z+1)
    simp only [min_eq_left ab.le,max_eq_right ab.le] at qv qh
    simp only [min_eq_right ab.le,max_eq_left ab.le] at rv rh
    let pq := p.append q (pf.trans qs.symm)
    let pqr := pq.append r (by simp [pq,qf,rs])
    have hPQ := simple_append (p := p) (q := q) (pf.trans qs.symm) pS qS
      (Finset.disjoint_left.mpr (by intro v hp hq; have := pv v hp; have := qv v hq; dsimp [z] at *; omega))
    have hPQR : pqr.Simple := by
      apply simple_append _ hPQ rS
      apply Finset.disjoint_left.mpr
      intro v hp hr
      obtain ⟨hy,_,_⟩ := rv v hr
      rcases Finset.mem_union.mp (verts_append .. ▸ hp) with h|h
      · have := pv v h; dsimp [z] at *; omega
      · have := qv v h; omega
    refine ⟨pqr,by simp [pqr,pq,ps],by simp [pqr,rf,z]; omega,hPQR,?_,?_,?_⟩
    · intro v ht
      simp only [pqr,pq,verts_append,Finset.mem_union] at ht
      rcases ht with (h|h)|h
      · have := pv v h; omega
      · have := qv v h; dsimp [z] at *; omega
      · have := rv v h; dsimp [z] at *; omega
    · intro x t xl xr yl yr
      simp only [pqr,pq,edges_append,Finset.mem_union]
      by_cases lt : t < z
      · exact Or.inl (Or.inl (ph x t xl xr yl lt))
      · have two : t = z ∨ t = z+1 := by dsimp [z] at *; omega
        rcases two with rfl|eq
        · exact Or.inl (Or.inr (qh x xl xr))
        · exact Or.inr (eq ▸ rh x xl xr)
    · intro x t hv
      simp only [pqr,pq,edges_append,Finset.mem_union] at hv
      exact hv.elim (fun h => h.elim (pe x t) (fun k => Or.inr (qe x t k))) (fun k => Or.inl (re x t k))

theorem must_have_one {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    ∃ c ∈ P.cells, P.label c = .one := by
  classical
  by_contra! no
  let R : ℤ := (C.lo Prod.fst).natAbs + 3 + ∑ c ∈ P.cells, (c.1.natAbs + c.2.natAbs : ℕ)
  have big : 2 < R := by dsimp [R]; omega
  have cb (c) (hc : c ∈ P.cells) : -R+1 < c.1 ∧ c.1+1 < R ∧ -R ≤ c.2 ∧ c.2+1 < R := by
    have h := Finset.single_le_sum (f := fun d : Cell => d.1.natAbs+d.2.natAbs)
      (fun _ _ => Nat.zero_le _) hc
    have ca := (@Int.le_natAbs c.1)
    have cb := (@Int.le_natAbs c.2)
    have ca' := (@Int.le_natAbs (-c.1))
    have cb' := (@Int.le_natAbs (-c.2))
    rw [Int.natAbs_neg] at ca' cb'
    have hz : (c.1.natAbs : ℤ) + c.2.natAbs ≤
        ((∑ t ∈ P.cells, (t.1.natAbs + t.2.natAbs)) : ℕ) := by exact_mod_cast h
    dsimp only [R]; omega
  let k := R.toNat
  have kr : (k:ℤ) = R := by dsimp [k]; omega
  obtain ⟨p,ps,pf,pS,pv,ph,pe⟩ := raster (-R) R (-R) (by omega) k
  rw [kr] at pf pv ph
  have pf' : p.finish = (-R,R) := by rw [pf]; congr 1; omega
  let t := horiz R (-R) (-R-1)
  let v := vertical (-R-1) R (-R)
  let b := horiz (-R) (-R-1) (-R)
  let pt := p.append t (by simp [t,pf'])
  let ptv := pt.append v (by simp [pt,t,v])
  let all := ptv.append b (by simp [ptv,v,b])
  have locT {q} (hq : q ∈ t.verts) : q.1 = -R ∧ q.2 = R := by have := hverts.mp hq; omega
  have locB {q} (hq : q ∈ b.verts) : q.1 = -R-1 ∧ q.2 = -R := by have := hverts.mp hq; omega
  have locV {q} (hq : q ∈ v.verts) : q.1 = -R-1 ∧ -R < q.2 := by have := mem_vertical_verts.mp hq; omega
  have s1 : pt.Simple := simple_append _ pS (hsimple R (-R) (-R-1))
    (Finset.disjoint_left.mpr (by intro q hp ht; have := pv _ hp; have := locT ht; omega))
  have s2 : ptv.Simple := by
    apply simple_append _ s1 (vertical_simple (-R-1) R (-R))
    apply Finset.disjoint_left.mpr
    intro q h hv
    have eq := locV hv
    rcases Finset.mem_union.mp (verts_append .. ▸ h) with hp|ht
    · have := pv _ hp; omega
    · have := locT ht; omega
  have s3 : all.Simple := by
    apply simple_append _ s2 (hsimple (-R) (-R-1) (-R))
    apply Finset.disjoint_left.mpr
    intro q h hb
    have eq := locB hb
    simp only [ptv,pt,verts_append,Finset.mem_union] at h
    rcases h with (hp|ht)|hv
    · have := pv _ hp; omega
    · have := locT ht; omega
    · have := locV hv; omega
  have closed : all.finish = all.start := by simp [all,ptv,pt,ps,b]
  have long : 3 ≤ all.len := by
    change 3 ≤ p.len + ((-R-1)- -R).natAbs + (-R-R).natAbs + (-R-(-R-1)).natAbs
    omega
  let D := all.close closed long s3
  have es : D.edges = p.edges ∪ t.edges ∪ v.edges ∪ b.edges := by simp [D,all,ptv,pt]
  have solved : Solves P D := by
    intro c hc
    obtain ⟨xl,xr,yl,yr⟩ := cb c hc
    have hor (z) (h : z = c.2 ∨ z = c.2+1) : Edge.hor c.1 z ∈ D.edges := by
      rw [es]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (ph _ _ (by omega) (by omega) (by omega) (by omega))))
    have ver (x) (h : x = c.1 ∨ x = c.1+1) : Edge.ver x c.2 ∉ D.edges := by
      rw [es]; intro e
      simp only [Finset.mem_union] at e
      rcases e with ((a|a)|a)|a
      · have := pe x c.2 a; omega
      · obtain ⟨_,bad,_⟩ := hedges.mp a; contradiction
      · obtain ⟨_,eq,_⟩ := mem_vertical_edges.mp a; have := (Edge.ver.inj eq).1; omega
      · obtain ⟨_,bad,_⟩ := hedges.mp a; contradiction
    have eq : D.edges ∩ Cell.sides c = horizontalSides c := by
      ext e
      simp only [Finset.mem_inter,Cell.sides,horizontalSides,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨u,h|h|h|h⟩ <;> subst e
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (ver _ (Or.inl rfl) u).elim
        · exact (ver _ (Or.inr rfl) u).elim
      · rintro (rfl|rfl) <;> exact ⟨hor _ (by simp),by simp⟩
    have two : P.label c = .two := by
      cases h : P.label c with
      | one => exact (no c hc h).elim
      | two => rfl
    simp [count,eq,horizontalSides,two,Clue.value]
  have edge : Edge.ver (-R-1) 0 ∈ D.edges := by
    rw [es]
    apply Finset.mem_union_left _
    apply Finset.mem_union_right
    exact mem_vertical_edges.mpr ⟨0,rfl,by omega⟩
  rw [hu.2 D solved] at edge
  obtain ⟨j,hj⟩ := (end_vertices edge).1
  have low := C.lo_le Prod.fst j
  rw [hj] at low
  change C.lo Prod.fst ≤ -R-1 at low
  dsimp [R] at low
  omega

end Stripes
end Cutoff
