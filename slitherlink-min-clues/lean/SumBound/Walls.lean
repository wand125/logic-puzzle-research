import SumBound.Count

namespace Cutoff
open Circle Cycle

namespace Cycle

def incident (C : Cycle) (p : C.Idx) : Finset Edge := {C.edge p, C.edge (prev p)}

theorem incident_card (C : Cycle) (p : C.Idx) : (C.incident p).card = 2 := by
  have ne : C.edge p ≠ C.edge (prev p) := by
    intro eq
    have e := congrArg next (C.edge_injective eq)
    exact next_ne (a := p) (by have := C.long; omega) (by simpa using e)
  simp [incident,ne]

theorem incident_used {C : Cycle} {p : C.Idx} {e : Edge} (h : e ∈ C.incident p) : e ∈ C.edges := by
  simp only [incident,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem incident_options {C : Cycle} {p : C.Idx} {e : Edge} {x y : ℤ}
    (pt : C.point p = (x,y)) (h : e ∈ C.incident p) :
    e = .hor (x-1) y ∨ e = .hor x y ∨ e = .ver x (y-1) ∨ e = .ver x y := by
  have endpt : C.point p = e.start ∨ C.point p = e.finish := by
    rcases (by simpa [incident] using h : e = C.edge p ∨ e = C.edge (prev p)) with rfl|rfl
    · rcases C.step p with a|a; exact Or.inl a.1; exact Or.inr a.2
    · have st := C.step (prev p)
      rw [next_prev] at st
      rcases st with a|a; exact Or.inr a.2; exact Or.inl a.1
  rw [pt] at endpt
  cases e <;> simp [Edge.start,Edge.finish] at * <;> omega

end Cycle

/-- The wall is at x. The adjacent inward vertex line is at u, and the
inward and outward columns of cells have left coordinates a and b. -/
structure Wall (C : Cycle) where
  x : ℤ
  u : ℤ
  a : ℤ
  b : ℤ
  reached : ∃ p, (C.point p).1 = x
  dir : (u = x+1 ∧ a = x ∧ b = x-1 ∧ ∀ p, x ≤ (C.point p).1) ∨
    (u = x-1 ∧ a = x-1 ∧ b = x ∧ ∀ p, (C.point p).1 ≤ x)

namespace Wall
variable {C : Cycle} (W : Wall C)

def left (C : Cycle) : Wall C :=
  ⟨C.lo Prod.fst, C.lo Prod.fst+1, C.lo Prod.fst, C.lo Prod.fst-1, C.lo_attained _,
    Or.inl ⟨rfl,rfl,rfl,C.lo_le _⟩⟩

def right (C : Cycle) : Wall C :=
  ⟨C.hi Prod.fst, C.hi Prod.fst-1, C.hi Prod.fst-1, C.hi Prod.fst, C.hi_attained _,
    Or.inr ⟨rfl,rfl,rfl,C.le_hi _⟩⟩

theorem outer_hor (y : ℤ) : Edge.hor W.b y ∉ C.edges := by
  intro h
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := end_vertices h
  rcases W.dir with ⟨_,_,b,wall⟩|⟨_,_,b,wall⟩
  · have v := wall p; rw [hp] at v; change W.x ≤ W.b at v; omega
  · have v := wall q; rw [hq] at v; change W.b+1 ≤ W.x at v; omega

theorem wall_options {p : C.Idx} {y} (hp : C.point p = (W.x,y)) {e}
    (he : e ∈ C.incident p) : e = .hor W.a y ∨ e = .ver W.x (y-1) ∨ e = .ver W.x y := by
  have opt := incident_options hp he
  have no := W.outer_hor y
  have used := incident_used he
  rcases W.dir with ⟨_,a,b,_⟩|⟨_,a,b,_⟩ <;> rcases opt with eq|eq|eq|eq <;> grind

theorem two_options {p : C.Idx} {e f : Edge}
    (opts : ∀ k ∈ C.incident p, k = e ∨ k = f) : e ∈ C.edges ∧ f ∈ C.edges := by
  have sub : C.incident p ⊆ {e,f} := fun k hk => by simpa using opts k hk
  have eq := Finset.eq_of_subset_of_card_le sub
    (by rw [incident_card]; exact (Finset.card_insert_le ..).trans (by simp))
  exact ⟨incident_used (p := p) (by simp [eq]), incident_used (p := p) (by simp [eq])⟩

private theorem inward_point {y} (h : Edge.hor W.a y ∈ C.edges) : ∃ p, C.point p = (W.u,y) := by
  obtain ⟨a,b⟩ := end_vertices h
  change (∃ p, C.point p = (W.a,y)) at a
  change (∃ p, C.point p = (W.a+1,y)) at b
  rcases W.dir with ⟨u,ha,_,_⟩|⟨u,ha,_,_⟩ <;> first | simpa [u,ha] using a | simpa [u,ha] using b

structure Ends (W : Wall C) where
  low : ℤ
  high : ℤ
  limits : ∀ p, (C.point p).1 = W.x → low ≤ (C.point p).2 ∧ (C.point p).2 ≤ high
  bottom : Edge.ver W.x low ∈ C.edges
  foot : Edge.hor W.a low ∈ C.edges
  innerLow : ∃ p, C.point p = (W.u,low)
  innerHigh : ∃ p, C.point p = (W.u,high)

theorem ends : Nonempty W.Ends := by
  classical
  obtain ⟨j,hj⟩ := W.reached
  have non : (C.column W.x).Nonempty := ⟨j,mem_column.mpr hj⟩
  obtain ⟨p,cp,minp⟩ := Finset.exists_min_image (C.column W.x) (fun i => (C.point i).2) non
  obtain ⟨q,cq,maxq⟩ := Finset.exists_max_image (C.column W.x) (fun i => (C.point i).2) non
  let l := (C.point p).2
  let h := (C.point q).2
  have pl : C.point p = (W.x,l) := Prod.ext (mem_column.mp cp) rfl
  have qh : C.point q = (W.x,h) := Prod.ext (mem_column.mp cq) rfl
  have lim (i : C.Idx) (ix : (C.point i).1 = W.x) : l ≤ (C.point i).2 ∧ (C.point i).2 ≤ h :=
    ⟨minp i (mem_column.mpr ix),maxq i (mem_column.mpr ix)⟩
  have low : Edge.ver W.x (l-1) ∉ C.edges := by
    intro e
    obtain ⟨i,hi⟩ := (end_vertices e).1
    have ly := (lim i (by simp [hi,Edge.start])).1
    simp [hi,Edge.start] at ly
  have high : Edge.ver W.x h ∉ C.edges := by
    intro e
    obtain ⟨i,hi⟩ := (end_vertices e).2
    have hy := (lim i (by simp [hi,Edge.finish])).2
    simp [hi,Edge.finish] at hy
  have btm : Edge.hor W.a l ∈ C.edges ∧ Edge.ver W.x l ∈ C.edges := by
    apply two_options (p := p)
    intro e he
    rcases W.wall_options pl he with v|v|v
    · exact Or.inl v
    · exact (low (v ▸ incident_used he)).elim
    · exact Or.inr v
  have top : Edge.hor W.a h ∈ C.edges ∧ Edge.ver W.x (h-1) ∈ C.edges := by
    apply two_options (p := q)
    intro e he
    rcases W.wall_options qh he with v|v|v
    · exact Or.inl v
    · exact Or.inr v
    · exact (high (v ▸ incident_used he)).elim
  exact ⟨⟨l,h,lim,btm.2,btm.1,W.inward_point btm.1,W.inward_point top.1⟩⟩

theorem inner_no_ray (E : W.Ends) {y} (old : Edge.ver W.x y ∈ C.edges) :
    ∀ i, i ∉ C.rays (W.a,y) := by
  intro i hit
  obtain ⟨e,se,ray⟩ := vertical_hit (mem_rays.mp hit)
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := end_vertices old
  have l := (E.limits p (by simp [hp,Edge.start])).1
  have h := (E.limits q (by simp [hq,Edge.finish])).2
  change C.point p = (W.x,y) at hp
  change C.point q = (W.x,y+1) at hq
  rw [hp] at l; rw [hq] at h
  simp only at l h
  have sides : e = .ver W.x y ∨ e = .ver W.u y := by
    simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at se
    rcases W.dir with ⟨u,a,_,_⟩|⟨u,a,_,_⟩ <;> rcases se with eq|eq <;> simp [eq,u,a]
  rcases sides with rfl|rfl
  · exact ray_unused ray old
  · rcases ray_below_or_above ray E.innerLow with a|a <;>
      rcases ray_below_or_above ray E.innerHigh with b|b <;>
        first | omega | exact C.top_bottom_ne a.1 b.1

private theorem clue_old {P : Puzzle} (sol : Solves P C) {c} (hc : c ∈ P.cells) :
    ∃ e ∈ C.edges, e ∈ Cell.sides c := by
  have p : 0 < C.count c := by rw [sol c hc]; cases P.label c <;> decide
  obtain ⟨e,he⟩ := Finset.card_pos.mp p
  exact ⟨e,(Finset.mem_inter.mp he).1,(Finset.mem_inter.mp he).2⟩

private theorem clue_x {P : Puzzle} (sol : Solves P C) {c} (hc : c ∈ P.cells) :
    ∃ p, (C.point p).1 = c.1 ∨ (C.point p).1 = c.1+1 := by
  obtain ⟨e,oe,se⟩ := clue_old sol hc
  obtain ⟨p,pt⟩ := (end_vertices oe).1
  refine ⟨p,?_⟩
  simp only [Cell.sides,Finset.mem_insert,Finset.mem_singleton] at se
  rcases se with rfl|rfl|rfl|rfl <;> simp [pt,Edge.start]

theorem outer_coupon {P : Puzzle} (sol : Solves P C) {c : Cell} (hc : c ∈ P.cells)
    (cx : c.1 = W.b) : c ∈ hardOnes P C ∧ ¬ (C.rays c).Nonempty := by
  classical
  have only {e} (k : e ∈ C.edges) (s : e ∈ Cell.sides c) : e = .ver W.x c.2 := by
    simp only [Cell.sides,Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl|rfl|rfl
    · exact (W.outer_hor _ (cx ▸ k)).elim
    · exact (W.outer_hor _ (cx ▸ k)).elim
    all_goals
      obtain ⟨j,hj⟩ := (end_vertices k).1
      rcases W.dir with ⟨_,_,b,wall⟩|⟨_,_,b,wall⟩
      all_goals
        have z := wall j
        rw [hj] at z
        simp only [Edge.start] at z
        congr 1
        omega
  obtain ⟨e,he,se⟩ := clue_old sol hc
  have old := only he se ▸ he
  have cnt : C.count c = 1 := by
    have eq : C.edges ∩ Cell.sides c = {Edge.ver W.x c.2} := by
      ext k
      simp only [Finset.mem_inter,Finset.mem_singleton]
      exact ⟨fun h => only h.1 h.2, fun h => h ▸ only he se ▸ ⟨he,se⟩⟩
    simp [count,eq]
  have lab := sol c hc
  have one : P.label c = .one := by cases h : P.label c <;> simp_all [Clue.value]
  have ns : ¬ C.Soft c := by
    rintro ⟨j,hj⟩
    have k := only (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      (sides_split c ▸ Finset.mem_union_left _ hj)
    simp [horizontalSides,k] at hj
  refine ⟨Finset.mem_filter.mpr ⟨hc,one,ns⟩,?_⟩
  rintro ⟨i,hit⟩
  obtain ⟨g,sg,rg⟩ := vertical_hit (mem_rays.mp hit)
  have un := ray_unused rg
  simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at sg
  rcases sg with rfl|rfl
  all_goals
    have rx := rg.1
    rcases W.dir with ⟨_,_,b,wall⟩|⟨_,_,b,wall⟩
    all_goals
      have v := wall i
      apply un
      convert old using 1
      congr 1
      omega

/-- All swapped rays leaving a wall miss the clues when its outer column is empty. -/
private theorem sideways {P : Puzzle} (sol : Solves P C) (empty : ∀ c ∈ P.cells, c.1 ≠ W.b)
    {i : C.Idx} (onWall : (C.point i).1 = W.x) :
    i ∈ C.swap.contacts ∧ ∀ c ∈ P.cells, i ∉ C.swap.rays c.swap := by
  have dir : (C.swap.Bottom i ∧ W.b = W.x-1 ∧ ∀ p, W.x ≤ (C.point p).1) ∨
      (C.swap.Top i ∧ W.b = W.x ∧ ∀ p, (C.point p).1 ≤ W.x) := by
    rcases W.dir with ⟨_,_,b,h⟩|⟨_,_,b,h⟩
    · exact Or.inl ⟨fun j _ => (onWall ▸ h j : (C.point i).1 ≤ (C.point j).1),b,h⟩
    · exact Or.inr ⟨fun j _ => (onWall ▸ h j : (C.point j).1 ≤ (C.point i).1),b,h⟩
  refine ⟨mem_contacts.mpr (dir.elim (fun a => Or.inr a.1) (fun a => Or.inl a.1)),?_⟩
  intro c hc hit
  obtain ⟨e,se,ray⟩ := vertical_hit (mem_rays.mp hit)
  obtain ⟨p,hp⟩ := clue_x sol hc
  have ne := empty c hc
  simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at se
  rcases se with rfl|rfl
  all_goals
    rcases dir with ⟨bot,b,wall⟩|⟨top,b,wall⟩
    all_goals
      have v := wall p
      rcases ray.2 with ⟨ht,z⟩|⟨hb,z⟩
      all_goals first | exact C.swap.top_bottom_ne ht bot | exact C.swap.top_bottom_ne top hb |
        (dsimp [Cycle.swap] at z; omega)

private theorem loss_next_zero (C : Cycle) (c : Cell) (j : C.Idx) (n : j ∉ C.old c) :
    loss C c j (next j) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro k hk
  obtain ⟨old,h⟩ := Finset.mem_inter.mp hk
  have h := mem_arc.mp h
  have many := C.long
  rw [dist_next,dist_self,if_pos (by omega)] at h
  have eq : k = j := dist_inj j (by rw [dist_self]; omega)
  exact n (eq ▸ old)

theorem marked_wall {P : Puzzle} (hu : UniqueSolution P C) (empty : ∀ c ∈ P.cells, c.1 ≠ W.b)
    {j : C.Idx} {y} (e : C.edge j = .ver W.x y) :
    (W.a,y) ∈ P.cells ∧ j ∈ C.old (W.a,y) := by
  classical
  have s := C.step j
  rw [e] at s
  have points : (C.point j).1 = W.x ∧ (C.point (next j)).1 = W.x := by
    rcases s with ⟨p,q⟩|⟨q,p⟩ <;> simp [p,q,Edge.start,Edge.finish]
  obtain ⟨cp,mp⟩ := W.sideways hu.1 empty points.1
  obtain ⟨cq,mq⟩ := W.sideways hu.1 empty points.2
  have ne : j ≠ next j := (next_ne (by have := C.long; omega)).symm
  obtain ⟨d,hd,ch⟩ := separated_of_unique (unique_swap hu) j cp (next j) cq ne
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
  have old' : j ∈ C.swap.old c.swap := by
    by_contra n
    exact ch (by rw [loss_next_zero C.swap c.swap j n,
      show gain C.swap c.swap j = 0 from if_neg (mp c hc),
      show gain C.swap c.swap (next j) = 0 from if_neg (mq c hc)])
  have k := old_of_edge.mp old'
  change (C.edge j).swap ∈ Cell.sides c.swap at k
  rw [e] at k
  simp [Cell.sides,Edge.swap] at k
  have nn := empty c hc
  have eq : c = (W.a,y) := by
    rcases W.dir with ⟨_,a,b,_⟩|⟨_,a,b,_⟩ <;> apply Prod.ext <;> dsimp <;> omega
  refine ⟨eq ▸ hc,old_of_edge.mpr ?_⟩
  rw [e]; rcases W.dir with ⟨_,a,_,_⟩|⟨_,a,_,_⟩ <;> simp [Cell.sides,a]

end Wall
end Cutoff
