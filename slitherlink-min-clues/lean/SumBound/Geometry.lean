import Cutoff

namespace Cutoff
open Circle Cycle

namespace Edge

def vertical : Edge → Prop
  | .ver .. => True
  | .hor .. => False

instance (e : Edge) : Decidable e.vertical := by cases e <;> unfold vertical <;> infer_instance

end Edge

namespace Cycle

theorem end_vertices {C : Cycle} {e : Edge} (he : e ∈ C.edges) :
    (∃ i, C.point i = e.start) ∧ (∃ i, C.point i = e.finish) := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
  rcases C.step j with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨⟨_,u⟩,⟨_,v⟩⟩
  · exact ⟨⟨_,u⟩,⟨_,v⟩⟩

/-- A cut between two columns crossed by a cycle edge is crossed again. -/
theorem other_rung {C : Cycle} {x y : ℤ} (he : Edge.hor x y ∈ C.edges) :
    ∃ z ≠ y, Edge.hor x z ∈ C.edges := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
  let f (i : C.Idx) := bit (x < (C.point i).1)
  have invariance : ∑ i : C.Idx, f (next i) = ∑ i : C.Idx, f i :=
    Fintype.sum_equiv (⟨next, prev, prev_next, next_prev⟩ : C.Idx ≃ C.Idx) _ _ (fun _ => rfl)
  by_contra! no
  have same (i : C.Idx) (hi : i ≠ a) : f (next i) = f i := by
    have st := C.step i
    cases h : C.edge i with
    | ver u v =>
      rw [h] at st
      rcases st with ⟨p,q⟩ | ⟨q,p⟩ <;> simp [f,p,q,Edge.start,Edge.finish]
    | hor u v =>
      have ne : u ≠ x := by
        rintro rfl
        by_cases hv : v = y
        · exact hi (C.edge_injective (by simpa [hv,ha] using h))
        · exact no v hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
      rw [h] at st
      rcases st with ⟨p,q⟩ | ⟨q,p⟩ <;> simp only [f,p,q,Edge.start,Edge.finish] <;>
        congr 1 <;> exact propext (by omega)
  have total (g : C.Idx → ℕ) :
      ∑ i, g i = ∑ i ∈ Finset.univ.erase a, g i + g a := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [total (fun i => f (next i)), total f] at invariance
  have rest := Finset.sum_congr (s₁ := Finset.univ.erase a) rfl
    (fun i h => same i (Finset.mem_erase.mp h).1)
  rw [rest] at invariance
  have atA := C.step a
  rw [ha] at atA
  rcases atA with ⟨p,q⟩ | ⟨q,p⟩ <;> simp [f,bit,p,q,Edge.start,Edge.finish] at invariance

theorem ray_below_or_above {C : Cycle} {i : C.Idx} {x y z : ℤ}
    (hr : C.OnRay i (.ver x y)) (v : ∃ j, C.point j = (x,z)) :
    (C.Top i ∧ z ≤ y) ∨ (C.Bottom i ∧ y < z) := by
  obtain ⟨j,hj⟩ := v
  obtain ⟨hx,h|h⟩ := hr
  · have t := h.1 j (mem_column.mpr (by simpa [hj] using hx))
    exact Or.inl ⟨h.1,by rw [hj] at t; dsimp at t; omega⟩
  · have t := h.1 j (mem_column.mpr (by simpa [hj] using hx))
    exact Or.inr ⟨h.1,by rw [hj] at t; dsimp at t; omega⟩

/-- Vertices on both sides on the same grid line prevent a contact. -/
theorem between_not_contact {C : Cycle} {p : C.Idx} {x y a b : ℤ}
    (hp : C.point p = (x,y)) (ha : ∃ i, C.point i = (x,a))
    (hb : ∃ i, C.point i = (x,b)) (lt : a < y) (gt : y < b) : p ∉ C.contacts := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  intro h
  rcases mem_contacts.mp h with h|h
  · have u := h j (by simp [hj,hp]); simp [hj,hp] at u; omega
  · have u := h i (by simp [hi,hp]); simp [hi,hp] at u; omega

/-- The two edges meeting at a specified vertex occupy successive cycle slots. -/
theorem consecutive_at {C : Cycle} {e f : Edge} (ne : e ≠ f) {v : Vertex}
    (he : e ∈ C.edges) (hf : f ∈ C.edges)
    (ve : v = e.start ∨ v = e.finish) (vf : v = f.start ∨ v = f.finish) :
    ∃ p, C.point (next p) = v ∧
      ((C.edge p = e ∧ C.edge (next p) = f) ∨ (C.edge p = f ∧ C.edge (next p) = e)) := by
  obtain ⟨a,_,ea⟩ := Finset.mem_image.mp he
  obtain ⟨b,_,eb⟩ := Finset.mem_image.mp hf
  have ab : a ≠ b := by rintro rfl; exact ne (ea.symm.trans eb)
  have en (i : C.Idx) {g : Edge} (eg : C.edge i = g) (vg : v = g.start ∨ v = g.finish) :
      C.point i = v ∨ C.point (next i) = v := by
    have st := C.step i
    rw [eg] at st
    rcases st with ⟨u,w⟩|⟨w,u⟩ <;> rcases vg with h|h <;> grind
  rcases en _ ea ve with ha|ha <;> rcases en _ eb vf with hb|hb
  · exact (ab (C.simple (ha.trans hb.symm))).elim
  · have h := C.simple (hb.trans ha.symm)
    exact ⟨b,hb,Or.inr ⟨eb,h ▸ ea⟩⟩
  · have h := C.simple (ha.trans hb.symm)
    exact ⟨a,ha,Or.inl ⟨ea,h ▸ eb⟩⟩
  · have h := congrArg prev (C.simple (ha.trans hb.symm))
    simp [ab] at h

theorem old_of_edge {C : Cycle} {c : Cell} {i : C.Idx} :
    i ∈ C.old c ↔ C.edge i ∈ Cell.sides c := by simp [old]

/-- For a 2 with a ray incidence, the gap between its two used sides is
a singleton whose vertex cannot itself be a vertical contact. -/
theorem hit_two_pocket {C : Cycle} {c : Cell} {i : C.Idx}
    (k : C.count c = 2) (hit : i ∈ C.rays c) :
    ∃ p, p ∈ C.old c ∧ next p ∈ C.old c ∧ next p ∉ C.contacts := by
  classical
  obtain ⟨x,y⟩ := c
  obtain ⟨g,hg,rg⟩ := vertical_hit (mem_rays.mp hit)
  let s := Cell.sides (x,y)
  have unused := ray_unused rg
  have sidecount : (C.edges ∩ s).card = 2 := k
  have positions {a b : ℤ} (h : Edge.hor a b ∈ C.edges) :
      (∃ j, C.point j = (a,b)) ∧ (∃ j, C.point j = (a+1,b)) := end_vertices h
  have verticals {a b : ℤ} (h : Edge.ver a b ∈ C.edges) :
      (∃ j, C.point j = (a,b)) ∧ (∃ j, C.point j = (a,b+1)) := end_vertices h
  have lower {r u : ℤ} (ru : r = x ∨ r = x+1) (uu : u = x ∨ u = x+1)
      (ray : C.OnRay i (.ver r y)) (e : Edge.hor x y ∈ C.edges) (f : Edge.ver u y ∈ C.edges)
      (p : C.Idx) (pt : C.point p = (u,y)) : p ∉ C.contacts := by
    obtain ⟨z,ne,hz⟩ := other_rung e
    have hitpos (z) (h : Edge.hor x z ∈ C.edges) : ∃ j, C.point j = (r,z) := by
      rcases ru with rfl|rfl; exact (positions h).1; exact (positions h).2
    have above := ray_below_or_above ray (hitpos _ e)
    have bnd := ray_below_or_above ray (hitpos _ hz)
    have lt : z < y := by
      rcases above with a|a <;> rcases bnd with b|b <;> first | omega | exact (C.top_bottom_ne a.1 b.1).elim
    apply between_not_contact pt (a := z) (b := y+1) _ (verticals f).2 lt (by omega)
    rcases uu with rfl|rfl; exact (positions hz).1; exact (positions hz).2
  have upper {r u : ℤ} (ru : r = x ∨ r = x+1) (uu : u = x ∨ u = x+1)
      (ray : C.OnRay i (.ver r y)) (e : Edge.hor x (y+1) ∈ C.edges) (f : Edge.ver u y ∈ C.edges)
      (p : C.Idx) (pt : C.point p = (u,y+1)) : p ∉ C.contacts := by
    obtain ⟨z,ne,hz⟩ := other_rung e
    have hitpos (z) (h : Edge.hor x z ∈ C.edges) : ∃ j, C.point j = (r,z) := by
      rcases ru with rfl|rfl; exact (positions h).1; exact (positions h).2
    have above := ray_below_or_above ray (hitpos _ e)
    have bnd := ray_below_or_above ray (hitpos _ hz)
    have gt : y+1 < z := by
      rcases above with a|a <;> rcases bnd with b|b <;> first | omega | exact (C.top_bottom_ne b.1 a.1).elim
    apply between_not_contact pt (a := y) (b := z) (verticals f).1 _ (by omega) gt
    rcases uu with rfl|rfl; exact (positions hz).1; exact (positions hz).2
  have packet {a : ℤ} (au : a = x ∨ a = x+1) {b : ℤ} (bu : b = y ∨ b = y+1)
      (e : Edge.hor x b ∈ C.edges) (f : Edge.ver a y ∈ C.edges)
      (h : ∀ p, C.point p = (a,b) → p ∉ C.contacts) : ∃ p, p ∈ C.old (x,y) ∧
        next p ∈ C.old (x,y) ∧ next p ∉ C.contacts := by
    obtain ⟨p,pt,ed⟩ := consecutive_at (v := (a,b)) (by simp : Edge.hor x b ≠ Edge.ver a y) e f
      (by rcases au with rfl|rfl <;> simp [Edge.start,Edge.finish])
      (by rcases bu with rfl|rfl <;> simp [Edge.start,Edge.finish])
    refine ⟨p,?_,?_,h _ pt⟩ <;> rw [old_of_edge] <;> rcases ed with ⟨ep,en⟩|⟨ep,en⟩ <;>
      simp [ep,en,Cell.sides,au,bu]
  have select {r u : ℤ} (ru : r = x ∨ r = x+1) (uu : u = x ∨ u = x+1)
      (ray : C.OnRay i (.ver r y)) (v : Edge.ver u y ∈ C.edges)
      (h : Edge.hor x y ∈ C.edges ∨ Edge.hor x (y+1) ∈ C.edges) :
      ∃ p, p ∈ C.old (x,y) ∧ next p ∈ C.old (x,y) ∧ next p ∉ C.contacts := by
    rcases h with a|a
    · exact packet uu (Or.inl rfl) a v (lower ru uu ray a v)
    · exact packet uu (Or.inr rfl) a v (upper ru uu ray a v)
  have neither (r) (ru : r = x ∨ r = x+1) (ray : C.OnRay i (.ver r y))
      (b : Edge.hor x y ∈ C.edges) (t : Edge.hor x (y+1) ∈ C.edges) : False := by
    have hp (z) (hz : Edge.hor x z ∈ C.edges) : ∃ j, C.point j = (r,z) := by
      rcases ru with rfl|rfl; exact (positions hz).1; exact (positions hz).2
    rcases ray_below_or_above ray (hp _ b) with h|h <;>
      rcases ray_below_or_above ray (hp _ t) with h'|h' <;> first | omega | exact C.top_bottom_ne h.1 h'.1
  simp only [verticalSides,Finset.mem_insert,Finset.mem_singleton] at hg
  have splitSides : C.edges ∩ s = s.filter (· ∈ C.edges) := by ext e; simp [and_comm]
  rw [splitSides] at sidecount
  rcases hg with rfl|rfl
  · have bad := neither x (Or.inl rfl) rg
    apply select (Or.inl rfl) (Or.inr rfl) rg
    all_goals
      by_cases b : Edge.hor x y ∈ C.edges <;> by_cases t : Edge.hor x (y+1) ∈ C.edges <;>
        by_cases v : Edge.ver (x+1) y ∈ C.edges <;>
        first | assumption | exact Or.inl b | exact Or.inr t | exact (bad b t).elim | simp [s,Cell.sides,b,t,v,unused,Finset.filter_insert,Finset.filter_singleton] at sidecount
  · have bad := neither (x+1) (Or.inr rfl) rg
    apply select (Or.inr rfl) (Or.inl rfl) rg
    all_goals
      by_cases b : Edge.hor x y ∈ C.edges <;> by_cases t : Edge.hor x (y+1) ∈ C.edges <;>
        by_cases v : Edge.ver x y ∈ C.edges <;>
        first | assumption | exact Or.inl b | exact Or.inr t | exact (bad b t).elim | simp [s,Cell.sides,b,t,v,unused,Finset.filter_insert,Finset.filter_singleton] at sidecount

end Cycle
end Cutoff
