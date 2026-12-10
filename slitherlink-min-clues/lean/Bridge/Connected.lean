import Bridge.Box

/-! The inside of a cycle is connected, and so is the outside. -/

namespace Cutoff
open Circle

attribute [local irreducible] Cycle.Inside

/-- Two cells share a side. -/
def Adj (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2 = d.2 + 1 ∨ d.2 = c.2 + 1)) ∨ (c.2 = d.2 ∧ (c.1 = d.1 + 1 ∨ d.1 = c.1 + 1))

/-- `d` can be reached from `c` by steps between cells sharing a side, all inside `S`. -/
def Conn (S : Cell → Prop) : Cell → Cell → Prop :=
  Relation.ReflTransGen (fun a b => Adj a b ∧ S a ∧ S b)

theorem Adj.symm {c d : Cell} (h : Adj c d) : Adj d c := by
  unfold Adj at *
  omega

theorem Conn.symm {S : Cell → Prop} {c d : Cell} (h : Conn S c d) : Conn S d c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih

theorem Conn.trans {S : Cell → Prop} {c d e : Cell} (h : Conn S c d) (h' : Conn S d e) :
    Conn S c e := Relation.ReflTransGen.trans h h'

theorem Conn.step {S : Cell → Prop} {c d : Cell} (h : Adj c d) (hc : S c) (hd : S d) :
    Conn S c d := Relation.ReflTransGen.single ⟨h, hc, hd⟩

theorem Conn.step2 {S : Cell → Prop} {c d : Cell} (b : Cell) (h : Adj c b) (h' : Adj b d)
    (hc : S c) (hb : S b) (hd : S d) : Conn S c d :=
  (Conn.step h hc hb).trans (Conn.step h' hb hd)

local macro "adj" : tactic => `(tactic| (unfold Adj; dsimp only; omega))

theorem conn_row (S : Cell → Prop) (a y : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → S (a + k, y)) → Conn S (a, y) (a + n, y) := by
  intro n
  induction n with
  | zero =>
    intro _
    have e : a + ((0 : ℕ) : ℤ) = a := by simp
    rw [e]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro h
    have h1 := ih (fun k hk => h k (by omega))
    refine Relation.ReflTransGen.tail h1 ⟨?_, h n (by omega), h (n+1) le_rfl⟩
    unfold Adj
    dsimp only
    push_cast
    omega

theorem conn_col (S : Cell → Prop) (x b : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → S (x, b + k)) → Conn S (x, b) (x, b + n) := by
  intro n
  induction n with
  | zero =>
    intro _
    have e : b + ((0 : ℕ) : ℤ) = b := by simp
    rw [e]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro h
    have h1 := ih (fun k hk => h k (by omega))
    refine Relation.ReflTransGen.tail h1 ⟨?_, h n (by omega), h (n+1) le_rfl⟩
    unfold Adj
    dsimp only
    push_cast
    omega

theorem conn_row_le (S : Cell → Prop) {a b : ℤ} (y : ℤ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → S (t, y)) : Conn S (a, y) (b, y) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  exact conn_row S a y n (fun k _ => h _ (by omega))

theorem conn_col_any (S : Cell → Prop) (x y y' : ℤ) (h : ∀ t, S (x, t)) :
    Conn S (x, y) (x, y') := by
  by_cases hy : y ≤ y'
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y' = y + n := ⟨(y' - y).toNat, by omega⟩
    exact conn_col S x y n (fun k _ => h _)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = y' + n := ⟨(y - y').toNat, by omega⟩
    exact (conn_col S x y' n (fun k _ => h _)).symm

/-- The cells on the two sides of an edge. -/
def Beside : Edge → Cell → Prop
  | .ver x y, c => (c.1 = x - 1 ∨ c.1 = x) ∧ c.2 = y
  | .hor x y, c => c.1 = x ∧ (c.2 = y - 1 ∨ c.2 = y)

/-- The four cells around a vertex. -/
def Around (v : Vertex) (c : Cell) : Prop :=
  (c.1 = v.1 - 1 ∨ c.1 = v.1) ∧ (c.2 = v.2 - 1 ∨ c.2 = v.2)

theorem beside_around {e : Edge} {p q : Vertex} {c : Cell} (h : e.Joins p q) (hb : Beside e c) :
    Around p c ∧ Around q c := by
  cases e <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Beside, Around, Edge.start, Edge.finish] at * <;> omega

theorem diag1 (IA IB ID IE σ : Prop) (h : ¬ ((IA ↔ ¬ IB) ∧ (ID ↔ ¬ IE) ∧ (IB ↔ ¬ IE)))
    (ha : IA ↔ σ) (he : IE ↔ σ) : (IB ↔ σ) ∨ (ID ↔ σ) := by tauto

theorem diag2 (IA IB ID IE σ : Prop) (h : ¬ ((IA ↔ ¬ IB) ∧ (ID ↔ ¬ IE) ∧ (IB ↔ ¬ IE)))
    (hb : IB ↔ σ) (hd : ID ↔ σ) : (IA ↔ σ) ∨ (IE ↔ σ) := by tauto

theorem pick (A B σ : Prop) (h : A ↔ ¬ B) : (A ↔ σ) ∨ (B ↔ σ) := by tauto

theorem differ (A B σ : Prop) (ha : A ↔ σ) (hb : ¬ (B ↔ σ)) : (A ↔ ¬ B) := by tauto

namespace Cycle
variable (C : Cycle)

/-- Two cells around a vertex on the same side of the cycle are connected on that side. -/
theorem conn_around (σ : Prop) (v : Vertex) {c d : Cell} (hc : Around v c) (hd : Around v d)
    (sc : C.Inside c ↔ σ) (sd : C.Inside d ↔ σ) :
    Conn (fun q => C.Inside q ↔ σ) c d := by
  obtain ⟨vx, vy⟩ := v
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  unfold Around at hc hd
  dsimp only at hc hd
  have hck := C.no_checkerboard vx vy
  have hc' : (vx - 1 = c1 ∨ vx = c1) ∧ (vy - 1 = c2 ∨ vy = c2) := by omega
  have hd' : (vx - 1 = d1 ∨ vx = d1) ∧ (vy - 1 = d2 ∨ vy = d2) := by omega
  clear hc hd
  rcases hc' with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hd' with ⟨rfl | rfl, rfl | rfl⟩ <;>
    first
      | exact Relation.ReflTransGen.refl
      | exact Conn.step (by adj) sc sd
      | exact (diag1 _ _ _ _ σ hck sc sd).elim
          (fun h => Conn.step2 (vx, vy-1) (by adj) (by adj) sc h sd)
          (fun h => Conn.step2 (vx-1, vy) (by adj) (by adj) sc h sd)
      | exact (diag1 _ _ _ _ σ hck sd sc).elim
          (fun h => Conn.step2 (vx, vy-1) (by adj) (by adj) sc h sd)
          (fun h => Conn.step2 (vx-1, vy) (by adj) (by adj) sc h sd)
      | exact (diag2 _ _ _ _ σ hck sc sd).elim
          (fun h => Conn.step2 (vx-1, vy-1) (by adj) (by adj) sc h sd)
          (fun h => Conn.step2 (vx, vy) (by adj) (by adj) sc h sd)
      | exact (diag2 _ _ _ _ σ hck sd sc).elim
          (fun h => Conn.step2 (vx-1, vy-1) (by adj) (by adj) sc h sd)
          (fun h => Conn.step2 (vx, vy) (by adj) (by adj) sc h sd)

/-- Each cycle edge has a cell on either side of the cycle next to it. -/
theorem exists_beside (σ : Prop) {e : Edge} (h : e ∈ C.edges) :
    ∃ d, Beside e d ∧ (C.Inside d ↔ σ) := by
  cases e with
  | hor x y =>
    rcases pick _ _ σ ((C.mem_edges_hor x y).mp h) with h' | h'
    · exact ⟨(x, y-1), by simp [Beside], h'⟩
    · exact ⟨(x, y), by simp [Beside], h'⟩
  | ver x y =>
    rcases pick _ _ σ ((C.mem_edges_ver x y).mp h) with h' | h'
    · exact ⟨(x-1, y), by simp [Beside], h'⟩
    · exact ⟨(x, y), by simp [Beside], h'⟩

theorem edge_mem (i : C.Idx) : C.edge i ∈ C.edges :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Cells next to cycle edges, on the same side, are connected on that side. -/
theorem conn_edges (σ : Prop) (i j : C.Idx) {c d : Cell}
    (hc : Beside (C.edge i) c) (sc : C.Inside c ↔ σ)
    (hd : Beside (C.edge j) d) (sd : C.Inside d ↔ σ) :
    Conn (fun q => C.Inside q ↔ σ) c d := by
  have key : ∀ n : ℕ, ∀ d, Beside (C.edge (next^[n] i)) d → (C.Inside d ↔ σ) →
      Conn (fun q => C.Inside q ↔ σ) c d := by
    intro n
    induction n with
    | zero =>
      intro d hd sd
      exact C.conn_around σ (C.point i) (beside_around (C.step i) hc).1
        (beside_around (C.step i) hd).1 sc sd
    | succ n ih =>
      intro d hd sd
      rw [Function.iterate_succ_apply'] at hd
      obtain ⟨m, hm, sm⟩ := C.exists_beside σ (C.edge_mem (next^[n] i))
      have h1 := ih m hm sm
      exact h1.trans (C.conn_around σ (C.point (next (next^[n] i)))
        (beside_around (C.step (next^[n] i)) hm).2
        (beside_around (C.step (next (next^[n] i))) hd).1 sm sd)
  have hj : next^[dist i j] i = j := by
    rw [← go_eq_iterate i _ (dist_lt i j), go_dist]
  rw [← hj] at hd
  exact key _ d hd sd

/-- Every cell is connected, on its side, to a cell next to a cycle edge. -/
theorem reach_edge (σ : Prop) (c : Cell) (sc : C.Inside c ↔ σ) :
    ∃ e ∈ C.edges, ∃ d, Beside e d ∧ (C.Inside d ↔ σ) ∧
      Conn (fun q => C.Inside q ↔ σ) c d := by
  classical
  obtain ⟨x, y⟩ := c
  by_cases hall : ∀ k : ℕ, (C.Inside (x + k, y) ↔ σ)
  · -- the whole ray to the right is on this side, so this is the outside
    set H := C.hi Prod.fst with hH
    obtain ⟨m, hm⟩ : ∃ m : ℕ, H ≤ x + m := ⟨(H - x).toNat, by omega⟩
    have hσ : ¬ σ := fun s => C.not_inside_col (Or.inr hm) y ((hall m).mpr s)
    have out : ∀ q, ¬ C.Inside q → (C.Inside q ↔ σ) :=
      fun q h => ⟨fun a => absurd a h, fun s => absurd s hσ⟩
    obtain ⟨y', hy'⟩ := C.inside_right_col
    have hn : ¬ C.Inside (H, y') := C.not_inside_col (Or.inr le_rfl) y'
    have he : Edge.ver H y' ∈ C.edges := by
      have h1 := C.inside_right (H - 1) y'
      rw [sub_add_cancel] at h1
      exact h1.mp ⟨fun _ => hn, fun _ => hy'⟩
    refine ⟨_, he, (H, y'), by simp [Beside], out _ hn, ?_⟩
    have k1 : Conn (fun q => C.Inside q ↔ σ) (x, y) (x + m, y) :=
      conn_row _ x y m (fun k _ => hall k)
    have k2 : Conn (fun q => C.Inside q ↔ σ) (x + m, y) (x + m, y') :=
      conn_col_any _ _ y y' (fun t => out _ (C.not_inside_col (Or.inr hm) t))
    have k3 : Conn (fun q => C.Inside q ↔ σ) (H, y') (x + m, y') :=
      conn_row_le _ y' hm (fun t ht => out _ (C.not_inside_col (Or.inr ht) y'))
    exact (k1.trans k2).trans k3.symm
  · -- walk to the right until the side changes
    push_neg at hall
    have hex : ∃ k : ℕ, ¬ (C.Inside (x + k, y) ↔ σ) := by
      obtain ⟨k, hk⟩ := hall
      exact ⟨k, fun h => by tauto⟩
    have hmin : ∀ k, k < Nat.find hex → (C.Inside (x + k, y) ↔ σ) :=
      fun k hk => not_not.mp (Nat.find_min hex hk)
    have hspec := Nat.find_spec hex
    have h0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      apply hspec
      have e : x + ((0 : ℕ) : ℤ) = x := by simp
      rw [e]
      exact sc
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hn] at hspec hmin
    have e : x + ((Nat.succ n : ℕ) : ℤ) = x + n + 1 := by push_cast; omega
    rw [e] at hspec
    have sn : C.Inside (x + n, y) ↔ σ := hmin n (Nat.lt_succ_self n)
    have he : Edge.ver (x + n + 1) y ∈ C.edges :=
      (C.inside_right (x + n) y).mp (differ _ _ σ sn hspec)
    refine ⟨_, he, (x + n, y), by simp [Beside], sn, ?_⟩
    exact conn_row _ x y n (fun k hk => hmin k (by omega))

/-- All cells on one side of the cycle are connected to each other. -/
theorem side_connected (σ : Prop) {c d : Cell} (sc : C.Inside c ↔ σ) (sd : C.Inside d ↔ σ) :
    Conn (fun q => C.Inside q ↔ σ) c d := by
  obtain ⟨e1, he1, c', b1, s1, k1⟩ := C.reach_edge σ c sc
  obtain ⟨e2, he2, d', b2, s2, k2⟩ := C.reach_edge σ d sd
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he2
  exact (k1.trans (C.conn_edges σ i j b1 s1 b2 s2)).trans k2.symm

/-- The inside of a cycle is connected. -/
theorem inside_connected {c d : Cell} (hc : C.Inside c) (hd : C.Inside d) :
    Conn C.Inside c d := by
  have e : (fun q => C.Inside q ↔ True) = C.Inside := by funext q; simp
  have h := C.side_connected True (c := c) (d := d) (by simpa using hc) (by simpa using hd)
  rwa [e] at h

/-- The outside of a cycle is connected, so the inside has no holes. -/
theorem outside_connected {c d : Cell} (hc : ¬ C.Inside c) (hd : ¬ C.Inside d) :
    Conn (fun q => ¬ C.Inside q) c d := by
  have e : (fun q => C.Inside q ↔ False) = (fun q => ¬ C.Inside q) := by funext q; simp
  have h := C.side_connected False (c := c) (d := d) (by simpa using hc) (by simpa using hd)
  rwa [e] at h

end Cycle
end Cutoff
