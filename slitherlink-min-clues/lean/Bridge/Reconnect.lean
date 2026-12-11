import Bridge.Block
import Bridge.Connected

/-! Cutting a corridor cell and reconnecting at another cell.

Flipping a cell `u` whose two opposite sides are on the cycle splits the cycle into two
cycles. Flipping then a cell `g` that touches both of them joins the two cycles into one.
The search program uses the resulting cycle as an alternative solution. -/

namespace Cutoff

open Circle Cell

attribute [local irreducible] Cycle.Inside

/-! ### Propositional helpers -/

private theorem pr_swap (A B : Prop) : (A ↔ ¬ B) ↔ (B ↔ ¬ A) := by tauto
private theorem pr_nn (A B : Prop) (h : ¬ (A ↔ ¬ B)) : (A ↔ B) := by tauto
private theorem pr_no1 (A B : Prop) (h : A ↔ ¬ B) (h' : A ↔ B) : False := by tauto
private theorem pr_no2 (A B X : Prop) (ha : A ↔ X) (hb : B ↔ X) (h : A ↔ ¬ B) : False := by tauto
private theorem pr_fin (A B X : Prop) (ha : A ↔ X) (hb : B ↔ ¬ X) (h : A ↔ B) : False := by tauto
private theorem pr_p1 (Q G U : Prop) (hq : Q ↔ U) (hg : G ↔ ¬ U) : (Q ↔ ¬ G) := by tauto
private theorem pr_p2 (Q G U : Prop) (hq : Q ↔ ¬ G) (hg : G ↔ ¬ U) : (Q ↔ U) := by tauto
private theorem pr_p3 (G U : Prop) (hg : G ↔ ¬ U) : (U ↔ ¬ G) := by tauto
private theorem pr_dd (A B X Y U : Prop) (ha : A ↔ X) (hb : B ↔ Y) (hx : X ↔ ¬ U) (hy : Y ↔ U) :
    (A ↔ ¬ B) := by tauto
private theorem pr_ex (P0 P2 A B G : Prop) (h0 : P0 ↔ (A ↔ ¬ G)) (h2 : P2 ↔ (B ↔ ¬ G))
    (h : A ↔ ¬ B) : (P0 ↔ ¬ P2) := by tauto
private theorem pr_ne (X' X F G : Prop) (h1 : X' ↔ X) (h2 : X' ↔ ((X ↔ F) ↔ G)) (hf : ¬ F)
    (hg : G) : False := by tauto

private theorem pr_join (a b p0 p1 p2 p3 : Prop) (f0 : p0 → a) (f2 : p2 → b) (fd : ¬ (a ∧ b))
    (f1 : p1 → ¬ (a ∨ b)) (f3 : p3 → ¬ (a ∨ b)) :
    (((¬ p0 ∧ a) ∨ (¬ p2 ∧ b)) ∨ p1 ∨ p3) ↔
      (((a ∨ b) ∧ ¬ (p0 ∨ p1 ∨ p2 ∨ p3)) ∨ ((p0 ∨ p1 ∨ p2 ∨ p3) ∧ ¬ (a ∨ b))) := by
  constructor
  · rintro ((⟨h0, ha⟩ | ⟨h2, hb⟩) | h1 | h3)
    · left
      refine ⟨Or.inl ha, ?_⟩
      rintro (h | h | h | h)
      · exact h0 h
      · exact f1 h (Or.inl ha)
      · exact fd ⟨ha, f2 h⟩
      · exact f3 h (Or.inl ha)
    · left
      refine ⟨Or.inr hb, ?_⟩
      rintro (h | h | h | h)
      · exact fd ⟨f0 h, hb⟩
      · exact f1 h (Or.inr hb)
      · exact h2 h
      · exact f3 h (Or.inr hb)
    · exact Or.inr ⟨Or.inr (Or.inl h1), f1 h1⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr h3)), f3 h3⟩
  · rintro (⟨ha | hb, hn⟩ | ⟨h | h | h | h, hn⟩)
    · exact Or.inl (Or.inl ⟨fun h => hn (Or.inl h), ha⟩)
    · exact Or.inl (Or.inr ⟨fun h => hn (Or.inr (Or.inr (Or.inl h))), hb⟩)
    · exact absurd (Or.inl (f0 h)) hn
    · exact Or.inr (Or.inl h)
    · exact absurd (Or.inr (f2 h)) hn
    · exact Or.inr (Or.inr h)

/-! ### The neighbour of a cell across a side -/

namespace Cell

/-- The cell on the other side of `side c n`. -/
def nb (c : Cell) (n : ℕ) : Cell :=
  if n % 4 = 0 then (c.1, c.2-1) else if n % 4 = 1 then (c.1+1, c.2)
  else if n % 4 = 2 then (c.1, c.2+1) else (c.1-1, c.2)

theorem nb_congr (c : Cell) {m n : ℕ} (h : m % 4 = n % 4) : nb c m = nb c n := by
  simp [nb, h]

theorem beside_self (c : Cell) (n : ℕ) : Beside (side c n) c := by
  obtain ⟨x, y⟩ := c
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [side, h, Beside]

theorem beside_nb (c : Cell) (n : ℕ) : Beside (side c n) (nb c n) := by
  obtain ⟨x, y⟩ := c
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [side, nb, h, Beside]

theorem nb_ne (c : Cell) (n : ℕ) : nb c n ≠ c := by
  obtain ⟨x, y⟩ := c
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [nb, h]

theorem beside_side {c d : Cell} {n : ℕ} (hb : Beside (side c n) d) : d = c ∨ d = nb c n := by
  obtain ⟨x, y⟩ := c
  obtain ⟨d1, d2⟩ := d
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp only [side, nb, h, Beside, Prod.mk.injEq] at hb ⊢ <;>
    simp at hb ⊢ <;> omega

theorem sides_cases (c : Cell) (s : ℕ) (e : Edge) :
    e ∈ sides c ↔ e = side c s ∨ e = side c (s+1) ∨ e = side c (s+2) ∨ e = side c (s+3) := by
  rw [mem_sides_iff c s]
  constructor
  · rintro ⟨t, ht, rfl⟩
    interval_cases t <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩

theorem beside_of_mem_sides {c : Cell} {e : Edge} (h : e ∈ sides c) : Beside e c := by
  rw [sides_cases c 0] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact beside_self c _

theorem side_mem_sides_nb (c : Cell) (n : ℕ) : side c n ∈ sides (nb c n) := by
  obtain ⟨x, y⟩ := c
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [side, nb, h, sides]

theorem adj_nb (s : ℕ) {x c : Cell} (h : Adj x c) : ∃ n, n < 4 ∧ x = nb c (s+n) := by
  have key : ∃ m, m < 4 ∧ x = nb c m := by
    obtain ⟨x1, x2⟩ := x
    obtain ⟨c1, c2⟩ := c
    unfold Adj at h
    dsimp only at h
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨2, by norm_num, by simp [nb, h1, h2]⟩
    · refine ⟨0, by norm_num, ?_⟩
      simp only [nb, Nat.zero_mod, if_true, Prod.mk.injEq]
      omega
    · exact ⟨1, by norm_num, by simp [nb, h1, h2]⟩
    · refine ⟨3, by norm_num, ?_⟩
      simp only [nb]
      norm_num
      omega
  obtain ⟨m, hm, rfl⟩ := key
  exact ⟨(m + 4 - s % 4) % 4, Nat.mod_lt _ (by norm_num), nb_congr c (by omega)⟩

end Cell

theorem adj_edge {c d : Cell} (h : Adj c d) : ∃ e, Beside e c ∧ Beside e d ∧ c ≠ d := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  unfold Adj at h
  dsimp only at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · refine ⟨.hor c1 c2, ?_, ?_, ?_⟩
    · first | (simp only [Beside]; omega) | simp [Beside]
    · simp only [Beside]; omega
    · intro h; rw [Prod.mk.injEq] at h; omega
  · refine ⟨.hor d1 d2, ?_, ?_, ?_⟩
    · simp only [Beside]; omega
    · first | (simp only [Beside]; omega) | simp [Beside]
    · intro h; rw [Prod.mk.injEq] at h; omega
  · refine ⟨.ver c1 c2, ?_, ?_, ?_⟩
    · first | (simp only [Beside]; omega) | simp [Beside]
    · simp only [Beside]; omega
    · intro h; rw [Prod.mk.injEq] at h; omega
  · refine ⟨.ver d1 d2, ?_, ?_, ?_⟩
    · simp only [Beside]; omega
    · first | (simp only [Beside]; omega) | simp [Beside]
    · intro h; rw [Prod.mk.injEq] at h; omega

namespace Cycle

/-- The two cells beside an edge are on opposite sides of a cycle iff the edge is on it. -/
theorem across (K : Cycle) {e : Edge} {c d : Cell} (hc : Beside e c) (hd : Beside e d)
    (hne : c ≠ d) : e ∈ K.edges ↔ (K.Inside c ↔ ¬ K.Inside d) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  cases e with
  | ver x y =>
    simp only [Beside] at hc hd
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hd1, hd2⟩ := hd
    subst hc2
    subst hd2
    rcases hc1 with h1 | h1 <;> rcases hd1 with h2 | h2 <;> subst h1 <;> subst h2 <;>
      first
      | exact absurd rfl hne
      | exact K.mem_edges_ver _ _
      | exact (K.mem_edges_ver _ _).trans (pr_swap _ _)
  | hor x y =>
    simp only [Beside] at hc hd
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hd1, hd2⟩ := hd
    subst hc1
    subst hd1
    rcases hc2 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> subst h1 <;> subst h2 <;>
      first
      | exact absurd rfl hne
      | exact K.mem_edges_hor _ _
      | exact (K.mem_edges_hor _ _).trans (pr_swap _ _)

/-- The inside predicate of `K` is constant along a path of cells none of whose steps
crosses an edge of `K`. -/
theorem transport (K : Cycle) (S : Cell → Prop)
    (hS : ∀ c d e, S c → S d → Beside e c → Beside e d → c ≠ d → e ∉ K.edges)
    {c d : Cell} (h : Conn S c d) : K.Inside c ↔ K.Inside d := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih =>
    obtain ⟨e, b1, b2, hne⟩ := adj_edge hbc.1
    have := mt (K.across b1 b2 hne).mpr (hS _ _ e hbc.2.1 hbc.2.2 b1 b2 hne)
    exact ih.trans (pr_nn _ _ this)

end Cycle

/-! ### Walks with one edge, and four walks closed into a cycle -/

namespace Walk

/-- The walk along one edge. -/
def single (e : Edge) (p q : Vertex) (h : e.Joins p q) : Walk where
  len := 1
  point i := if i = 0 then p else q
  edge _ := e
  step i hi := by
    have h0 : i = 0 := by omega
    subst h0
    simpa using h

@[simp] theorem single_start (e : Edge) (p q : Vertex) (h) : (single e p q h).start = p := by
  simp [single, start]

@[simp] theorem single_finish (e : Edge) (p q : Vertex) (h) : (single e p q h).finish = q := by
  simp [single, finish]

@[simp] theorem single_verts (e : Edge) (p q : Vertex) (h) : (single e p q h).verts = {p} := by
  simp [single, verts]

@[simp] theorem single_edges (e : Edge) (p q : Vertex) (h) : (single e p q h).edges = {e} := by
  simp [single, edges]

theorem single_simple (e : Edge) (p q : Vertex) (h) : (single e p q h).Simple := by
  intro i hi j hj _
  have hi' : i < 1 := hi
  have hj' : j < 1 := hj
  omega

/-- Four walks, each ending where the next begins, with disjoint vertex sets, form a cycle. -/
theorem four (W1 S1 W2 S2 : Walk) (a1 : W1.finish = S1.start) (a2 : S1.finish = W2.start)
    (a3 : W2.finish = S2.start) (a4 : S2.finish = W1.start)
    (s1 : W1.Simple) (s2 : S1.Simple) (s3 : W2.Simple) (s4 : S2.Simple)
    (d12 : Disjoint W1.verts S1.verts) (d13 : Disjoint W1.verts W2.verts)
    (d23 : Disjoint S1.verts W2.verts) (d14 : Disjoint W1.verts S2.verts)
    (d24 : Disjoint S1.verts S2.verts) (d34 : Disjoint W2.verts S2.verts)
    (hl : 3 ≤ W1.len + S1.len + W2.len + S2.len) :
    ∃ C' : Cycle, C'.edges = W1.edges ∪ S1.edges ∪ W2.edges ∪ S2.edges ∧
      ∀ v, (∃ k : C'.Idx, C'.point k = v) ↔ v ∈ W1.verts ∪ S1.verts ∪ W2.verts ∪ S2.verts := by
  have b2 : (W1.append S1 a1).finish = W2.start := by rw [finish_append]; exact a2
  have b3 : ((W1.append S1 a1).append W2 b2).finish = S2.start := by rw [finish_append]; exact a3
  have hc : (((W1.append S1 a1).append W2 b2).append S2 b3).finish
      = (((W1.append S1 a1).append W2 b2).append S2 b3).start := by
    rw [finish_append, start_append, start_append, start_append]; exact a4
  have hs : (((W1.append S1 a1).append W2 b2).append S2 b3).Simple := by
    apply simple_append b3 (simple_append b2 (simple_append a1 s1 s2 d12) s3 ?_) s4 ?_
    · rw [verts_append, Finset.disjoint_union_left]; exact ⟨d13, d23⟩
    · rw [verts_append, verts_append, Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨d14, d24⟩, d34⟩
  refine ⟨(((W1.append S1 a1).append W2 b2).append S2 b3).close hc hl hs, ?_, ?_⟩
  · rw [edges_close, edges_append, edges_append, edges_append]
  · intro v
    rw [points_close, verts_append, verts_append, verts_append]

end Walk

namespace Circle

variable {N : ℕ}

theorem dist_eq_zero {i m : Fin N} : dist i m = 0 ↔ m = i := by
  constructor
  · intro h
    exact dist_inj i (by rw [h, dist_self])
  · rintro rfl
    exact dist_self _

theorem mem_arc_next {i b m : Fin N} (hib : i ≠ b) :
    m ∈ arc (next i) b ↔ m ∈ arc i b ∧ m ≠ i := by
  have h0 : dist i b ≠ 0 := (dist_pos hib).ne'
  have hb := dist_lt i b
  have hm := dist_lt i m
  rw [mem_arc, mem_arc, dist_from_next, dist_from_next, if_neg h0]
  by_cases h : m = i
  · subst h
    rw [dist_self, if_pos rfl]
    constructor
    · intro h1; omega
    · rintro ⟨-, h1⟩; exact absurd rfl h1
  · have h1 : dist i m ≠ 0 := fun h' => h (dist_eq_zero.mp h')
    rw [if_neg h1]
    constructor
    · intro h2; exact ⟨by omega, h⟩
    · rintro ⟨h2, -⟩; omega

theorem mem_arc_next_self {m0 m : Fin N} : m ∈ arc (next m0) m0 ↔ m ≠ m0 := by
  have hm := dist_lt m0 m
  rw [mem_arc, dist_from_next, dist_from_next, dist_self, if_pos rfl]
  by_cases h : m = m0
  · subst h
    rw [dist_self, if_pos rfl]
    constructor
    · intro h1; omega
    · intro h1; exact absurd rfl h1
  · have h1 : dist m0 m ≠ 0 := fun h' => h (dist_eq_zero.mp h')
    rw [if_neg h1]
    constructor
    · intro _; exact h
    · intro _; omega

end Circle

namespace Cycle

/-- All edges of a cycle except one, as an arc. -/
theorem arc_erase (D : Cycle) (m : D.Idx) :
    (arc (next m) m).image D.edge = D.edges.erase (D.edge m) := by
  ext e
  simp only [Finset.mem_image, Finset.mem_erase, mem_arc_next_self]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun h => hx (D.edge_injective h), D.edge_mem x⟩
  · rintro ⟨hne, he⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨x, fun h => hne (by rw [h]), rfl⟩

/-- A chord: an edge off the cycle joining two of its vertices closes one of the two arcs
between them into a cycle. -/
theorem chord (C : Cycle) {a b : C.Idx} (e : Edge) (hj : e.Joins (C.point a) (C.point b))
    (he : e ∉ C.edges) :
    ∃ K : Cycle, K.edges = (arc b a).image C.edge ∪ {e} ∧
      ∀ v, (∃ k : K.Idx, K.point k = v) ↔ (v ∈ (arc b a).image C.point ∨ v = C.point a) := by
  have hab : a ≠ b := fun h => hj.ne (by rw [h])
  have hl := C.long
  have hlen : 3 ≤ dist b a + (Walk.single e _ _ hj).len := by
    show 3 ≤ dist b a + 1
    by_contra hcon
    have hp := dist_pos hab.symm
    have hd : dist b a = 1 := by omega
    have hn : next b = a := by
      apply dist_inj b
      rw [dist_next, dist_self, hd]
      simp; omega
    have hs := C.step b
    rw [hn] at hs
    exact he ((hj.symm.unique hs) ▸ C.edge_mem b)
  obtain ⟨K, hK, hV⟩ := C.arc_replace hab (Walk.single e _ _ hj) (Walk.single_start ..)
    (Walk.single_finish ..) (Walk.single_simple _ _ _ _)
    (by intro t h0 h1; have h1' : t < 1 := h1; omega) hlen
  refine ⟨K, by rw [hK, Walk.single_edges], fun v => ?_⟩
  rw [hV, Walk.single_verts, Finset.mem_singleton]

/-- A cycle can be traversed so that a given edge is passed in a given direction. -/
theorem orient (D : Cycle) {e : Edge} (he : e ∈ D.edges) {p q : Vertex} (hj : e.Joins p q) :
    ∃ D' : Cycle, D'.edges = D.edges ∧
      (∀ v, (∃ k : D'.Idx, D'.point k = v) ↔ ∃ k : D.Idx, D.point k = v) ∧
      ∃ m : D'.Idx, D'.edge m = e ∧ D'.point m = p ∧ D'.point (next m) = q := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
  rcases (D.step j).endpoint hj with h | h
  · refine ⟨D, rfl, fun v => Iff.rfl, j, rfl, h.symm, ?_⟩
    have hs := D.step j
    rw [← h] at hs
    exact hs.other hj
  · have e1 : D.reverse.edge (D.rev (next j)) = D.edge j := by
      show D.edge (prev (D.rev (D.rev (next j)))) = _
      rw [rev_rev, prev_next]
    have e2 : D.reverse.point (D.rev (next j)) = p := by
      show D.point (D.rev (D.rev (next j))) = _
      rw [rev_rev]; exact h.symm
    refine ⟨D.reverse, D.reverse_edges, D.reverse_point_iff, D.rev (next j), e1, e2, ?_⟩
    have hs := D.reverse.step (D.rev (next j))
    rw [e1, e2] at hs
    exact hs.other hj

/-- Two cycles without a common vertex that pass along opposite sides of a cell `g` are
joined into one cycle by replacing those two sides with the other two sides of `g`. -/
theorem join (D1 D2 : Cycle) (hd : ∀ k m, D1.point k ≠ D2.point m) (g : Cell) (t : ℕ)
    (h1 : side g t ∈ D1.edges) (h2 : side g (t+2) ∈ D2.edges) :
    ∃ C' : Cycle, C'.edges = (D1.edges.erase (side g t) ∪ D2.edges.erase (side g (t+2)))
      ∪ {side g (t+1), side g (t+3)} := by
  obtain ⟨E1, hE1, hV1, m1, hm1, hp1, hn1⟩ := D1.orient h1 (side_joins g t).symm
  obtain ⟨E2, hE2, hV2, m2, hm2, hp2, hn2⟩ := D2.orient h2 (side_joins g (t+2)).symm
  have hd' : ∀ k m, E1.point k ≠ E2.point m := by
    intro k m he
    obtain ⟨k', hk'⟩ := (hV1 _).mp ⟨k, rfl⟩
    obtain ⟨m', hm'⟩ := (hV2 _).mp ⟨m, rfl⟩
    exact hd k' m' (hk'.trans (he.trans hm'.symm))
  rw [← hE1, ← hE2]
  have c2 : corner g (t+1+1) = corner g (t+2) := corner_congr g (by omega)
  have c3 : corner g (t+2+1) = corner g (t+3) := corner_congr g (by omega)
  have c4 : corner g (t+3+1) = corner g t := corner_congr g (by omega)
  rw [c3] at hp2
  have J1 : (side g (t+1)).Joins (corner g (t+1)) (corner g (t+2)) := by
    have h := side_joins g (t+1); rwa [c2] at h
  have J3 : (side g (t+3)).Joins (corner g (t+3)) (corner g t) := by
    have h := side_joins g (t+3); rwa [c4] at h
  have l1 : 0 < dist (next m1) m1 := dist_pos (next_ne (by have := E1.long; omega))
  have l2 : 0 < dist (next m2) m2 := dist_pos (next_ne (by have := E2.long; omega))
  obtain ⟨C', hC', -⟩ := Walk.four (E1.walkArc (next m1) m1)
    (Walk.single _ _ _ J1) (E2.walkArc (next m2) m2) (Walk.single _ _ _ J3)
    (by rw [walkArc_finish, Walk.single_start]; exact hp1)
    (by rw [walkArc_start, Walk.single_finish]; exact hn2.symm)
    (by rw [walkArc_finish, Walk.single_start]; exact hp2)
    (by rw [walkArc_start, Walk.single_finish]; exact hn1.symm)
    (E1.walkArc_simple _ _) (Walk.single_simple _ _ _ _) (E2.walkArc_simple _ _)
    (Walk.single_simple _ _ _ _)
    (by
      rw [walkArc_verts, Walk.single_verts, Finset.disjoint_singleton_right]
      intro h
      obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h
      rw [E1.simple (ex.trans hp1.symm)] at hx
      exact not_mem_arc_self _ _ hx)
    (by
      rw [walkArc_verts, walkArc_verts, Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨x, -, ex⟩ := Finset.mem_image.mp hv
      obtain ⟨y, -, ey⟩ := Finset.mem_image.mp hv'
      exact hd' x y (ex.trans ey.symm))
    (by
      rw [walkArc_verts, Walk.single_verts, Finset.disjoint_singleton_left]
      intro h
      obtain ⟨y, -, ey⟩ := Finset.mem_image.mp h
      exact hd' m1 y (hp1.trans ey.symm))
    (by
      rw [walkArc_verts, Walk.single_verts, Finset.disjoint_singleton_right]
      intro h
      obtain ⟨x, -, ex⟩ := Finset.mem_image.mp h
      exact hd' x m2 (ex.trans hp2.symm))
    (by
      rw [Walk.single_verts, Walk.single_verts, Finset.disjoint_singleton]
      intro h
      have := corner_inj g h
      omega)
    (by
      rw [walkArc_verts, Walk.single_verts, Finset.disjoint_singleton_right]
      intro h
      obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp h
      rw [E2.simple (ey.trans hp2.symm)] at hy
      exact not_mem_arc_self _ _ hy)
    (by
      show 3 ≤ dist (next m1) m1 + 1 + dist (next m2) m2 + 1
      omega)
  refine ⟨C', ?_⟩
  rw [hC', walkArc_edges, walkArc_edges, arc_erase, arc_erase, hm1, hm2, Walk.single_edges,
    Walk.single_edges]
  ext e
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-! ### Cutting: the cycle splits into two -/

/-- If two opposite sides of `u` are on the cycle and the other two are not, then replacing
the former by the latter gives two cycles without a common vertex. -/
theorem split (C : Cycle) (u : Cell) (s : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u) :
    ∃ K1 K2 : Cycle, K1.edges ∪ K2.edges = symmDiff C.edges (sides u) ∧
      Disjoint K1.edges K2.edges ∧ (∀ k m, K1.point k ≠ K2.point m) ∧
      side u (s+1) ∈ K1.edges ∧ K1.edges ⊆ insert (side u (s+1)) C.edges := by
  have e0 : side u s ∈ C.edges :=
    (C.across (beside_nb u s) (beside_self u s) (nb_ne u s)).mpr h0
  obtain ⟨C0, hE, -, i, hi, hpi, hpn⟩ := C.orient e0 (side_joins u s)
  have eI : C0.Inside = C.Inside := funext fun q => propext (inside_congr hE q)
  rw [← eI] at h0 h1 h2 h3
  rw [← hE]
  clear e0 eI hE C
  have e0 : side u s ∈ C0.edges :=
    (C0.across (beside_nb u s) (beside_self u s) (nb_ne u s)).mpr h0
  have e2 : side u (s+2) ∈ C0.edges :=
    (C0.across (beside_nb u (s+2)) (beside_self u (s+2)) (nb_ne u (s+2))).mpr h2
  have e1 : side u (s+1) ∉ C0.edges := fun h =>
    pr_no1 _ _ ((C0.across (beside_nb u (s+1)) (beside_self u (s+1)) (nb_ne u (s+1))).mp h) h1
  have e3 : side u (s+3) ∉ C0.edges := fun h =>
    pr_no1 _ _ ((C0.across (beside_nb u (s+3)) (beside_self u (s+3)) (nb_ne u (s+3))).mp h) h3
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp e2
  have hij : i ≠ j := by
    rintro rfl
    have := side_inj u (hi.symm.trans hj)
    omega
  have c2 : corner u (s+1+1) = corner u (s+2) := corner_congr u (by omega)
  have c3 : corner u (s+2+1) = corner u (s+3) := corner_congr u (by omega)
  have c4 : corner u (s+3+1) = corner u s := corner_congr u (by omega)
  have J1 : (side u (s+1)).Joins (corner u (s+2)) (corner u (s+1)) := by
    have h := (side_joins u (s+1)).symm; rwa [c2] at h
  have J2 : (side u (s+2)).Joins (corner u (s+2)) (corner u (s+3)) := by
    have h := side_joins u (s+2); rwa [c3] at h
  have J3 : (side u (s+3)).Joins (corner u s) (corner u (s+3)) := by
    have h := (side_joins u (s+3)).symm; rwa [c4] at h
  have hsj := C0.step j
  rw [hj] at hsj
  rcases J2.endpoint hsj with hpj | hpj
  · -- the two sides are passed in opposite directions around `u`: the cycle splits
    have hpnj : C0.point (next j) = corner u (s+3) := by
      rw [hpj] at hsj; exact (J2.other hsj).symm
    obtain ⟨K1, hK1, hV1⟩ := C0.chord (a := j) (b := next i) (side u (s+1))
      (by rw [hpj, hpn]; exact J1) e1
    obtain ⟨K2, hK2, hV2⟩ := C0.chord (a := i) (b := next j) (side u (s+3))
      (by rw [hpi, hpnj]; exact J3) e3
    have m1 : ∀ m, m ∈ arc (next i) j ↔ (m ∈ arc i j ∧ m ≠ i) := fun m => mem_arc_next hij
    have m2 : ∀ m, m ∈ arc (next j) i ↔ (m ∉ arc i j ∧ m ≠ j) := fun m =>
      (mem_arc_next hij.symm).trans (and_congr_left' (arc_compl hij m))
    have ii : i ∈ arc i j := by rw [mem_arc, dist_self]; exact dist_pos hij
    have jj : j ∉ arc i j := not_mem_arc_self i j
    refine ⟨K1, K2, ?_, ?_, ?_, ?_, ?_⟩
    · ext e
      rw [Finset.mem_union, hK1, hK2, Finset.mem_symmDiff, sides_cases u s]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ((⟨m, hm, rfl⟩ | rfl) | (⟨m, hm, rfl⟩ | rfl))
        · left
          obtain ⟨hm1, hm2⟩ := (m1 m).mp hm
          refine ⟨C0.edge_mem m, ?_⟩
          rintro (h | h | h | h)
          · exact hm2 (C0.edge_injective (h.trans hi.symm))
          · exact e1 (by rw [← h]; exact C0.edge_mem m)
          · have hmj := C0.edge_injective (h.trans hj.symm)
            rw [hmj] at hm1
            exact jj hm1
          · exact e3 (by rw [← h]; exact C0.edge_mem m)
        · right
          exact ⟨Or.inr (Or.inl rfl), e1⟩
        · left
          obtain ⟨hm1, hm2⟩ := (m2 m).mp hm
          refine ⟨C0.edge_mem m, ?_⟩
          rintro (h | h | h | h)
          · have hmi := C0.edge_injective (h.trans hi.symm)
            rw [hmi] at hm1
            exact hm1 ii
          · exact e1 (by rw [← h]; exact C0.edge_mem m)
          · exact hm2 (C0.edge_injective (h.trans hj.symm))
          · exact e3 (by rw [← h]; exact C0.edge_mem m)
        · right
          exact ⟨Or.inr (Or.inr (Or.inr rfl)), e3⟩
      · rintro (⟨he, hns⟩ | ⟨hs, hne⟩)
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp he
          have hmi : m ≠ i := fun h => hns (Or.inl (by rw [h]; exact hi))
          have hmj : m ≠ j := fun h => hns (Or.inr (Or.inr (Or.inl (by rw [h]; exact hj))))
          by_cases hm : m ∈ arc i j
          · left; left; exact ⟨m, (m1 m).mpr ⟨hm, hmi⟩, rfl⟩
          · right; left; exact ⟨m, (m2 m).mpr ⟨hm, hmj⟩, rfl⟩
        · rcases hs with rfl | rfl | rfl | rfl
          · exact absurd e0 hne
          · left; right; rfl
          · exact absurd e2 hne
          · right; right; rfl
    · rw [Finset.disjoint_left]
      intro e h1' h2'
      rw [hK1] at h1'
      rw [hK2] at h2'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at h1' h2'
      rcases h1' with ⟨m, hm, rfl⟩ | rfl <;> rcases h2' with ⟨m', hm', he⟩ | he
      · have := C0.edge_injective he
        rw [this] at hm'
        exact ((m2 m).mp hm').1 ((m1 m).mp hm).1
      · exact e3 (by rw [← he]; exact C0.edge_mem m)
      · exact e1 (by rw [← he]; exact C0.edge_mem m')
      · have := side_inj u he
        omega
    · intro k m he
      have a1 := (hV1 _).mp ⟨k, rfl⟩
      have a2 := (hV2 _).mp ⟨m, he.symm⟩
      simp only [Finset.mem_image] at a1 a2
      rcases a1 with ⟨x, hx, ex⟩ | ex <;> rcases a2 with ⟨y, hy, ey⟩ | ey
      · have := C0.simple (ex.trans ey.symm)
        rw [this] at hx
        exact ((m2 y).mp hy).1 ((m1 y).mp hx).1
      · have := C0.simple (ex.trans ey)
        exact ((m1 x).mp hx).2 this
      · have := C0.simple (ey.trans ex)
        exact ((m2 y).mp hy).2 this
      · exact hij (C0.simple (ey.symm.trans ex))
    · rw [hK1]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · intro e he
      rw [hK1] at he
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
      rcases he with ⟨m, -, rfl⟩ | rfl
      · exact Finset.mem_insert_of_mem (C0.edge_mem m)
      · exact Finset.mem_insert_self _ _
  · -- the two sides are passed in the same direction around `u`: impossible
    exfalso
    have hpnj : C0.point (next j) = corner u (s+2) := by
      rw [hpj] at hsj; exact (J2.symm.other hsj).symm
    have hne : i ≠ next j := by
      intro h
      have h' := congrArg C0.point h
      rw [hpi, hpnj] at h'
      have := corner_inj u h'
      omega
    obtain ⟨K, hK, -⟩ := C0.chord (a := next j) (b := next i) (side u (s+1))
      (by rw [hpnj, hpn]; exact J1) e1
    have mK : ∀ m, m ∈ arc (next i) (next j) ↔ (m ∈ arc i (next j) ∧ m ≠ i) :=
      fun m => mem_arc_next hne
    have ei : side u s ∉ K.edges := by
      rw [hK]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      rintro (⟨m, hm, he⟩ | he)
      · exact ((mK m).mp hm).2 (C0.edge_injective (he.trans hi.symm))
      · have := side_inj u he
        omega
    have ej : side u (s+2) ∈ K.edges := by
      rw [hK]
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨j, (mK j).mpr ⟨?_, hij.symm⟩, hj⟩
      have hd := dist_next i j
      have hpos := dist_pos hne
      rw [mem_arc]
      split_ifs at hd <;> omega
    have a0 : K.Inside (nb u s) ↔ K.Inside u :=
      pr_nn _ _ (mt (K.across (beside_nb u s) (beside_self u s) (nb_ne u s)).mpr ei)
    have a2 : K.Inside (nb u (s+2)) ↔ ¬ K.Inside u :=
      (K.across (beside_nb u (s+2)) (beside_self u (s+2)) (nb_ne u (s+2))).mp ej
    have conn := C0.side_connected (¬ C0.Inside u) h0 h2
    have tr := K.transport _ (by
      intro c d e sc sd bc bd hne' he
      have sc : C0.Inside c ↔ ¬ C0.Inside u := sc
      have sd : C0.Inside d ↔ ¬ C0.Inside u := sd
      rw [hK] at he
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
      rcases he with ⟨m, -, rfl⟩ | rfl
      · exact pr_no2 _ _ _ sc sd ((C0.across bc bd hne').mp (C0.edge_mem m))
      · rcases beside_side bc with h | h
        · rw [h] at sc
          exact pr_no1 _ _ sc Iff.rfl
        · rw [h] at sc
          exact pr_no1 _ _ sc h1) conn
    exact pr_fin _ _ _ a0 a2 tr

/-! ### Reconnecting -/

/-- The cells on the same side as `u`, other than `u`: after `u` has been flipped, these
are the cells that are still on that side. -/
def Rest (C : Cycle) (u : Cell) (q : Cell) : Prop := (C.Inside q ↔ C.Inside u) ∧ q ≠ u

open Classical in
theorem odd_symmDiff_sides (E : Finset Edge) (p q : Cell) :
    Odd ((symmDiff E (Cell.sides p)).filter (ray q)).card ↔
      (Odd (E.filter (ray q)).card ↔ q ≠ p) := by
  rw [Nat.odd_iff, Nat.odd_iff]
  have hf : (symmDiff E (Cell.sides p)).filter (ray q)
      = symmDiff (E.filter (ray q)) ((Cell.sides p).filter (ray q)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf, card_symmDiff_mod]
  have hs : ((Cell.sides p).filter (ray q)).card % 2 = if q = p then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    obtain ⟨px, py⟩ := p
    obtain ⟨qx, qy⟩ := q
    simp only [Cell.sides, ray, Prod.mk.injEq]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    split_ifs <;> omega
  split_ifs at hs with hqp
  · subst hqp
    simp only [ne_eq, not_true_eq_false, iff_false]
    omega
  · simp only [ne_eq, hqp, not_false_eq_true, iff_true]
    omega

/-- The inside predicate after the sides of two cells have been toggled. -/
theorem inside_two {C C' : Cycle} {p g : Cell}
    (h : C'.edges = symmDiff (symmDiff C.edges (Cell.sides p)) (Cell.sides g)) (q : Cell) :
    C'.Inside q ↔ ((C.Inside q ↔ q ≠ p) ↔ q ≠ g) := by
  classical
  rw [inside_iff, inside_iff, tally_eq_card, tally_eq_card, h, odd_symmDiff_sides,
    odd_symmDiff_sides]

private theorem join_eq (A B : Finset Edge) (g : Cell) (t : ℕ) (hA : side g t ∈ A)
    (hB : side g (t+2) ∈ B) (hdis : Disjoint A B) (n1 : side g (t+1) ∉ A ∪ B)
    (n3 : side g (t+3) ∉ A ∪ B) :
    (A.erase (side g t) ∪ B.erase (side g (t+2))) ∪ {side g (t+1), side g (t+3)}
      = symmDiff (A ∪ B) (Cell.sides g) := by
  ext e
  have f0 : e = side g t → e ∈ A := fun h => h ▸ hA
  have f2 : e = side g (t+2) → e ∈ B := fun h => h ▸ hB
  have fd : ¬ (e ∈ A ∧ e ∈ B) := fun h => Finset.disjoint_left.mp hdis h.1 h.2
  have f1 : e = side g (t+1) → ¬ (e ∈ A ∨ e ∈ B) := fun h h' =>
    n1 (h ▸ Finset.mem_union.mpr h')
  have f3 : e = side g (t+3) → ¬ (e ∈ A ∨ e ∈ B) := fun h h' =>
    n3 (h ▸ Finset.mem_union.mpr h')
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_symmDiff, sides_cases g t]
  exact pr_join _ _ _ _ _ _ f0 f2 fd f1 f3

theorem mem_cut {C : Cycle} {u g : Cell} (hgu : g ≠ u) (hg : C.Inside g ↔ ¬ C.Inside u)
    (n : ℕ) (q : Rest C u (nb g n)) : side g n ∈ symmDiff C.edges (Cell.sides u) := by
  rw [Finset.mem_symmDiff]
  left
  refine ⟨(C.across (beside_nb g n) (beside_self g n) (nb_ne g n)).mpr (pr_p1 _ _ _ q.1 hg), ?_⟩
  intro h
  rcases beside_side (beside_of_mem_sides h) with h' | h'
  · exact hgu h'.symm
  · exact q.2 h'.symm

theorem not_mem_cut {C : Cycle} {u g : Cell} (hgu : g ≠ u) (hg : C.Inside g ↔ ¬ C.Inside u)
    (n : ℕ) (r : ¬ Rest C u (nb g n)) : side g n ∉ symmDiff C.edges (Cell.sides u) := by
  rw [Finset.mem_symmDiff]
  rintro (⟨hc, hns⟩ | ⟨hs, hnc⟩)
  · apply r
    have h := (C.across (beside_nb g n) (beside_self g n) (nb_ne g n)).mp hc
    exact ⟨pr_p2 _ _ _ h hg, fun h' => hns (by rw [← h']; exact side_mem_sides_nb g n)⟩
  · rcases beside_side (beside_of_mem_sides hs) with h' | h'
    · exact hgu h'.symm
    · apply hnc
      apply (C.across (beside_nb g n) (beside_self g n) (nb_ne g n)).mpr
      rw [← h']
      exact pr_p3 _ _ hg

/-- Cut and reconnect. The cell `u` has two opposite neighbours on its own side and two on
the other side. The cell `g` is on the other side; once `u` has been flipped, two opposite
neighbours of `g` are still on the side of `u`, and they are connected, within that side
and without passing through `u`, to the two neighbours of `u`, one to each. Then flipping
`u` and `g` gives the inside of another cycle. -/
theorem reconnect (C : Cycle) (u g : Cell) (s t : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u)
    (hgu : g ≠ u) (hg : C.Inside g ↔ ¬ C.Inside u)
    (q0 : Rest C u (nb g t)) (q2 : Rest C u (nb g (t+2)))
    (r1 : ¬ Rest C u (nb g (t+1))) (r3 : ¬ Rest C u (nb g (t+3)))
    (k0 : Conn (Rest C u) (nb g t) (nb u (s+1)))
    (k2 : Conn (Rest C u) (nb g (t+2)) (nb u (s+3))) :
    ∃ C' : Cycle, (∀ q, C'.Inside q ↔ flips C.Inside [u, g] q) ∧ C'.edges ≠ C.edges := by
  obtain ⟨K1, K2, hU, hD, hV, c1, sub⟩ := C.split u s h0 h2 h1 h3
  have e3 : side u (s+3) ∉ C.edges := fun h =>
    pr_no1 _ _ ((C.across (beside_nb u (s+3)) (beside_self u (s+3)) (nb_ne u (s+3))).mp h) h3
  have n3 : side u (s+3) ∉ K1.edges := by
    intro h
    rcases Finset.mem_insert.mp (sub h) with h' | h'
    · have := side_inj u h'
      omega
    · exact e3 h'
  have tr : ∀ {c d : Cell}, Conn (Rest C u) c d → (K1.Inside c ↔ K1.Inside d) := by
    intro c d h
    refine K1.transport _ ?_ h
    intro c d e sc sd bc bd hne he
    rcases Finset.mem_insert.mp (sub he) with h' | h'
    · rw [h'] at bc bd
      rcases beside_side bc with hc | hc
      · exact sc.2 hc
      · rcases beside_side bd with hd | hd
        · exact sd.2 hd
        · exact hne (hc.trans hd.symm)
    · exact pr_no2 _ _ _ sc.1 sd.1 ((C.across bc bd hne).mp h')
  have b1 : K1.Inside (nb u (s+1)) ↔ ¬ K1.Inside u :=
    (K1.across (beside_nb u (s+1)) (beside_self u (s+1)) (nb_ne u (s+1))).mp c1
  have b3 : K1.Inside (nb u (s+3)) ↔ K1.Inside u :=
    pr_nn _ _ (mt (K1.across (beside_nb u (s+3)) (beside_self u (s+3)) (nb_ne u (s+3))).mpr n3)
  have dd : K1.Inside (nb g t) ↔ ¬ K1.Inside (nb g (t+2)) :=
    pr_dd _ _ _ _ _ (tr k0) (tr k2) b1 b3
  have ex : side g t ∈ K1.edges ↔ side g (t+2) ∉ K1.edges :=
    pr_ex _ _ _ _ _ (K1.across (beside_nb g t) (beside_self g t) (nb_ne g t))
      (K1.across (beside_nb g (t+2)) (beside_self g (t+2)) (nb_ne g (t+2))) dd
  have gE0 : side g t ∈ K1.edges ∪ K2.edges := by rw [hU]; exact mem_cut hgu hg t q0
  have gE2 : side g (t+2) ∈ K1.edges ∪ K2.edges := by rw [hU]; exact mem_cut hgu hg (t+2) q2
  have gN1 : side g (t+1) ∉ K1.edges ∪ K2.edges := by rw [hU]; exact not_mem_cut hgu hg (t+1) r1
  have gN3 : side g (t+3) ∉ K1.edges ∪ K2.edges := by rw [hU]; exact not_mem_cut hgu hg (t+3) r3
  have fin : ∀ C' : Cycle,
      C'.edges = symmDiff (symmDiff C.edges (Cell.sides u)) (Cell.sides g) →
      (∀ q, C'.Inside q ↔ flips C.Inside [u, g] q) ∧ C'.edges ≠ C.edges := by
    intro C' hE
    refine ⟨fun q => inside_two hE q, fun he => ?_⟩
    exact pr_ne _ _ _ _ (inside_congr he u) (inside_two hE u) (fun h => h rfl) hgu.symm
  by_cases hk : side g t ∈ K1.edges
  · have h2K2 : side g (t+2) ∈ K2.edges := (Finset.mem_union.mp gE2).resolve_left (ex.mp hk)
    obtain ⟨C', hC'⟩ := join K1 K2 hV g t hk h2K2
    refine ⟨C', fin C' ?_⟩
    rw [hC', join_eq _ _ g t hk h2K2 hD gN1 gN3, hU]
  · have hk2 : side g (t+2) ∈ K1.edges := by
      by_contra h
      exact hk (ex.mpr h)
    have h0K2 : side g t ∈ K2.edges := (Finset.mem_union.mp gE0).resolve_left hk
    obtain ⟨C', hC'⟩ := join K2 K1 (fun k m h => hV m k h.symm) g t h0K2 hk2
    refine ⟨C', fin C' ?_⟩
    rw [Finset.union_comm] at gN1 gN3 hU
    rw [hC', join_eq _ _ g t h0K2 hk2 hD.symm gN1 gN3, hU]

/-- Once `u` has been flipped, every remaining cell of its side is connected to one of the
two neighbours of `u` on that side. -/
theorem rest_cases (C : Cycle) (u : Cell) (s : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    {x : Cell} (hx : Rest C u x) :
    Conn (Rest C u) x (nb u (s+1)) ∨ Conn (Rest C u) x (nb u (s+3)) := by
  have key : ∀ y, Conn (fun q => C.Inside q ↔ C.Inside u) y u →
      y = u ∨ Conn (Rest C u) y (nb u (s+1)) ∨ Conn (Rest C u) y (nb u (s+3)) := by
    intro y hy
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head a c hab _ ih =>
      by_cases hau : a = u
      · exact Or.inl hau
      right
      have ra : Rest C u a := ⟨hab.2.1, hau⟩
      have hadj : Adj a c := hab.1
      by_cases hcu : c = u
      · rw [hcu] at hadj
        obtain ⟨n, hn, hn'⟩ := adj_nb s hadj
        rw [hn'] at ra ⊢
        interval_cases n
        · exact (pr_no1 _ _ h0 ra.1).elim
        · exact Or.inl Relation.ReflTransGen.refl
        · exact (pr_no1 _ _ h2 ra.1).elim
        · exact Or.inr Relation.ReflTransGen.refl
      · have rc : Rest C u c := ⟨hab.2.2, hcu⟩
        rcases ih with h | h | h
        · exact absurd h hcu
        · exact Or.inl ((Conn.step hadj ra rc).trans h)
        · exact Or.inr ((Conn.step hadj ra rc).trans h)
  rcases key x (C.side_connected (C.Inside u) hx.1 Iff.rfl) with h | h | h
  · exact absurd h hx.2
  · exact Or.inl h
  · exact Or.inr h

/-- Cut and reconnect with two candidates. One side of `g1` is known to be connected to one
neighbour of `u`, one side of `g2` to the other neighbour, and the remaining sides of `g1`
and `g2` are connected to each other. Then the reconnection works at `g1` or at `g2`. -/
theorem reconnect_two (C : Cycle) (u g1 g2 : Cell) (s t1 t2 : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u)
    (hg1u : g1 ≠ u) (hg1 : C.Inside g1 ↔ ¬ C.Inside u)
    (q10 : Rest C u (nb g1 t1)) (q12 : Rest C u (nb g1 (t1+2)))
    (r11 : ¬ Rest C u (nb g1 (t1+1))) (r13 : ¬ Rest C u (nb g1 (t1+3)))
    (hg2u : g2 ≠ u) (hg2 : C.Inside g2 ↔ ¬ C.Inside u)
    (q20 : Rest C u (nb g2 t2)) (q22 : Rest C u (nb g2 (t2+2)))
    (r21 : ¬ Rest C u (nb g2 (t2+1))) (r23 : ¬ Rest C u (nb g2 (t2+3)))
    (k1 : Conn (Rest C u) (nb g1 t1) (nb u (s+1)))
    (k2 : Conn (Rest C u) (nb g2 t2) (nb u (s+3)))
    (kx : Conn (Rest C u) (nb g1 (t1+2)) (nb g2 (t2+2))) :
    (∃ C' : Cycle, (∀ q, C'.Inside q ↔ flips C.Inside [u, g1] q) ∧ C'.edges ≠ C.edges) ∨
    (∃ C' : Cycle, (∀ q, C'.Inside q ↔ flips C.Inside [u, g2] q) ∧ C'.edges ≠ C.edges) := by
  rcases C.rest_cases u s h0 h2 q12 with h | h
  · right
    have c4 : nb g2 (t2+2+2) = nb g2 t2 := nb_congr g2 (by omega)
    have c3 : nb g2 (t2+2+1) = nb g2 (t2+3) := nb_congr g2 (by omega)
    have c5 : nb g2 (t2+2+3) = nb g2 (t2+1) := nb_congr g2 (by omega)
    exact C.reconnect u g2 s (t2+2) h0 h2 h1 h3 hg2u hg2 q22 (by rw [c4]; exact q20)
      (by rw [c3]; exact r23) (by rw [c5]; exact r21) (kx.symm.trans h) (by rw [c4]; exact k2)
  · left
    exact C.reconnect u g1 s t1 h0 h2 h1 h3 hg1u hg1 q10 q12 r11 r13 k1 h

end Cycle

/-! ### The statements the search relies on -/

private theorem blocked_of {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (F : Cell → Prop)
    (C' : Cycle) (hin : ∀ q, C'.Inside q ↔ F q) (hne : C'.edges ≠ C.edges) :
    ∃ c ∈ P.cells, oppCount F c ≠ oppCount C.Inside c ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2) := by
  obtain ⟨c, hc, hcount⟩ := blocked hu C' hne
  have e : C'.Inside = F := funext fun q => propext (hin q)
  rw [Cycle.count_eq_oppCount, Cycle.count_eq_oppCount, e] at hcount
  refine ⟨c, hc, hcount, ?_⟩
  rw [← Cycle.count_eq_oppCount]
  exact clue_count hu.1 hc

/-- Cutting at `u` and reconnecting at `g` changes the number of boundary sides of some clue
cell of a puzzle with a unique solution. -/
theorem reconnect_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (u g : Cell)
    (s t : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u)
    (hgu : g ≠ u) (hg : C.Inside g ↔ ¬ C.Inside u)
    (q0 : C.Rest u (nb g t)) (q2 : C.Rest u (nb g (t+2)))
    (r1 : ¬ C.Rest u (nb g (t+1))) (r3 : ¬ C.Rest u (nb g (t+3)))
    (k0 : Conn (C.Rest u) (nb g t) (nb u (s+1)))
    (k2 : Conn (C.Rest u) (nb g (t+2)) (nb u (s+3))) :
    ∃ c ∈ P.cells, oppCount (flips C.Inside [u, g]) c ≠ oppCount C.Inside c ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2) := by
  obtain ⟨C', hin, hne⟩ := C.reconnect u g s t h0 h2 h1 h3 hgu hg q0 q2 r1 r3 k0 k2
  exact blocked_of hu _ C' hin hne

/-- The two-candidate form: some clue cell changes under the reconnection at `g1` or under
the reconnection at `g2`. -/
theorem reconnect_two_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (u g1 g2 : Cell) (s t1 t2 : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u)
    (hg1u : g1 ≠ u) (hg1 : C.Inside g1 ↔ ¬ C.Inside u)
    (q10 : C.Rest u (nb g1 t1)) (q12 : C.Rest u (nb g1 (t1+2)))
    (r11 : ¬ C.Rest u (nb g1 (t1+1))) (r13 : ¬ C.Rest u (nb g1 (t1+3)))
    (hg2u : g2 ≠ u) (hg2 : C.Inside g2 ↔ ¬ C.Inside u)
    (q20 : C.Rest u (nb g2 t2)) (q22 : C.Rest u (nb g2 (t2+2)))
    (r21 : ¬ C.Rest u (nb g2 (t2+1))) (r23 : ¬ C.Rest u (nb g2 (t2+3)))
    (k1 : Conn (C.Rest u) (nb g1 t1) (nb u (s+1)))
    (k2 : Conn (C.Rest u) (nb g2 t2) (nb u (s+3)))
    (kx : Conn (C.Rest u) (nb g1 (t1+2)) (nb g2 (t2+2))) :
    ∃ c ∈ P.cells, (oppCount (flips C.Inside [u, g1]) c ≠ oppCount C.Inside c ∨
        oppCount (flips C.Inside [u, g2]) c ≠ oppCount C.Inside c) ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2) := by
  rcases C.reconnect_two u g1 g2 s t1 t2 h0 h2 h1 h3 hg1u hg1 q10 q12 r11 r13 hg2u hg2 q20 q22
    r21 r23 k1 k2 kx with ⟨C', hin, hne⟩ | ⟨C', hin, hne⟩
  · obtain ⟨c, hc, h, h'⟩ := blocked_of hu _ C' hin hne
    exact ⟨c, hc, Or.inl h, h'⟩
  · obtain ⟨c, hc, h, h'⟩ := blocked_of hu _ C' hin hne
    exact ⟨c, hc, Or.inr h, h'⟩

end Cutoff
