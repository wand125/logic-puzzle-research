import Bridge.Splice
import Mathlib.Order.SymmDiff
import Mathlib.Data.Finset.SymmDiff

/-! Flipping one cell: the sides of the cell that lie on the cycle are replaced by the
other sides. -/

namespace Cutoff
open Circle

namespace Cell

/-- Corners of a cell in cyclic order, indexed modulo 4. -/
def corner (c : Cell) (n : ℕ) : Vertex :=
  if n % 4 = 0 then (c.1, c.2) else if n % 4 = 1 then (c.1+1, c.2)
  else if n % 4 = 2 then (c.1+1, c.2+1) else (c.1, c.2+1)

/-- Sides of a cell in cyclic order: `side c n` joins `corner c n` and `corner c (n+1)`. -/
def side (c : Cell) (n : ℕ) : Edge :=
  if n % 4 = 0 then .hor c.1 c.2 else if n % 4 = 1 then .ver (c.1+1) c.2
  else if n % 4 = 2 then .hor c.1 (c.2+1) else .ver c.1 c.2

theorem corner_congr (c : Cell) {m n : ℕ} (h : m % 4 = n % 4) : corner c m = corner c n := by
  simp [corner, h]

theorem side_congr (c : Cell) {m n : ℕ} (h : m % 4 = n % 4) : side c m = side c n := by
  simp [side, h]

theorem corner_inj (c : Cell) {m n : ℕ} (h : corner c m = corner c n) : m % 4 = n % 4 := by
  unfold corner at h
  split_ifs at h <;> first | omega | (simp [Prod.ext_iff] at h)

theorem side_inj (c : Cell) {m n : ℕ} (h : side c m = side c n) : m % 4 = n % 4 := by
  unfold side at h
  split_ifs at h <;> first | omega | (simp at h)

theorem side_joins (c : Cell) (n : ℕ) : (side c n).Joins (corner c n) (corner c (n+1)) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h' : (n+1) % 4 = 1 := by omega
    simp [side, corner, h, h', Edge.Joins, Edge.start, Edge.finish]
  · have h' : (n+1) % 4 = 2 := by omega
    simp [side, corner, h, h', Edge.Joins, Edge.start, Edge.finish]
  · have h' : (n+1) % 4 = 3 := by omega
    simp [side, corner, h, h', Edge.Joins, Edge.start, Edge.finish]
  · have h' : (n+1) % 4 = 0 := by omega
    simp [side, corner, h, h', Edge.Joins, Edge.start, Edge.finish]

theorem mem_sides_iff (c : Cell) (s : ℕ) (e : Edge) :
    e ∈ sides c ↔ ∃ t, t < 4 ∧ e = side c (s+t) := by
  constructor
  · intro h
    simp only [sides, Finset.mem_insert, Finset.mem_singleton] at h
    have key : ∀ u, u < 4 → e = side c u → ∃ t, t < 4 ∧ e = side c (s+t) := by
      intro u hu he
      refine ⟨(u + 4 - s % 4) % 4, Nat.mod_lt _ (by norm_num), ?_⟩
      rw [he]
      exact side_congr c (by omega)
    rcases h with h | h | h | h
    · exact key 0 (by norm_num) (by rw [h]; simp [side])
    · exact key 2 (by norm_num) (by rw [h]; simp [side])
    · exact key 3 (by norm_num) (by rw [h]; simp [side])
    · exact key 1 (by norm_num) (by rw [h]; simp [side])
  · rintro ⟨t, -, rfl⟩
    unfold side sides
    split_ifs <;> simp

end Cell

open Cell

namespace Cycle

theorem go_eq_iterate {N : ℕ} (a : Fin N) (t : ℕ) (ht : t < N) : go a t = next^[t] a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega), next_go a t ht]

/-- A run of consecutive sides of a cell on the cycle is traversed consecutively. -/
theorem path_iter (D : Cycle) (c : Cell) (s k : ℕ) (i : D.Idx)
    (h0 : D.point i = corner c s) (h1 : D.edge i = side c s)
    (hin : ∀ t < k, side c (s+t) ∈ D.edges) :
    ∀ t, t ≤ k → D.point (next^[t] i) = corner c (s+t) ∧
      (t < k → D.edge (next^[t] i) = side c (s+t)) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨by simpa using h0, fun _ => by simpa using h1⟩
  | succ t ih =>
    intro ht
    obtain ⟨hp, he⟩ := ih (by omega)
    have he := he (by omega)
    rw [Function.iterate_succ_apply']
    set j := next^[t] i with hj
    have hstep := D.step j
    rw [he, hp] at hstep
    have hnext : D.point (next j) = corner c (s+(t+1)) :=
      hstep.other (side_joins c (s+t))
    refine ⟨hnext, fun ht' => ?_⟩
    have hjoin : (side c (s+(t+1))).Joins (D.point (next j)) (corner c (s+(t+1)+1)) := by
      rw [hnext]; exact side_joins c (s+(t+1))
    have hne : side c (s+(t+1)) ≠ D.edge (prev (next j)) := by
      rw [prev_next, he]
      intro h
      have := side_inj c h
      omega
    exact (D.follow (hin _ ht') hjoin hne).1

theorem flip_oriented (D : Cycle) (c : Cell) (s k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (i : D.Idx)
    (h0 : D.point i = corner c s) (h1 : D.edge i = side c s)
    (hin : ∀ t < k, side c (s+t) ∈ D.edges)
    (hout : ∀ t, k ≤ t → t < 4 → side c (s+t) ∉ D.edges)
    (hfar : ∀ t, k < t → t < 4 → ∀ j : D.Idx, D.point j ≠ corner c (s+t)) :
    ∃ C' : Cycle, C'.edges = symmDiff D.edges (Cell.sides c) := by
  have hp := D.path_iter c s k i h0 h1 hin
  -- the cycle is longer than the run
  have hN : k < D.length := by
    have hinj : Function.Injective (fun t : Fin (k+1) => next^[t.val] i) := by
      intro t t' h
      have h2 : corner c (s+t.val) = corner c (s+t'.val) := by
        rw [← (hp t.val (by omega)).1, ← (hp t'.val (by omega)).1]
        exact congrArg D.point h
      have := corner_inj c h2
      apply Fin.ext
      omega
    have := Fintype.card_le_of_injective _ hinj
    simp at this
    omega
  have hgo : ∀ t, t ≤ k → go i t = next^[t] i := fun t ht => go_eq_iterate i t (by omega)
  set b := go i k with hb
  have hdist : dist i b = k := dist_go i hN
  have hab : i ≠ b := by
    intro h
    rw [← h, dist_self] at hdist
    omega
  have hpb : D.point b = corner c (s+k) := by rw [hb, hgo k le_rfl]; exact (hp k le_rfl).1
  have harc : ∀ e, e ∈ (arc i b).image D.edge ↔ ∃ t, t < k ∧ e = side c (s+t) := by
    intro e
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      rw [mem_arc, hdist] at hj
      refine ⟨dist i j, hj, ?_⟩
      have := (hp (dist i j) (by omega)).2 hj
      rw [← hgo _ (by omega), go_dist] at this
      exact this
    · rintro ⟨t, ht, rfl⟩
      refine Finset.mem_image.mpr ⟨go i t, ?_, ?_⟩
      · rw [mem_arc, hdist, dist_go i (by omega)]; exact ht
      · rw [hgo t (by omega)]; exact (hp t (by omega)).2 ht
  let w : Walk :=
    { len := 4 - k
      point := fun t => corner c (s + 4 - t)
      edge := fun t => side c (s + 3 - t)
      step := by
        intro t ht
        have h := (side_joins c (s + 3 - t)).symm
        rw [corner_congr c (show (s + 3 - t + 1) % 4 = (s + 4 - t) % 4 by omega),
          corner_congr c (show (s + 3 - t) % 4 = (s + 4 - (t+1)) % 4 by omega)] at h
        exact h }
  have hs : w.start = D.point i := by
    rw [h0]; exact corner_congr c (by omega)
  have hf : w.finish = D.point b := by
    rw [hpb]; exact corner_congr c (by show (s + 4 - (4 - k)) % 4 = (s + k) % 4; omega)
  have hsim : w.Simple := by
    intro t ht t' ht' h
    have ht : t < 4 - k := ht
    have ht' : t' < 4 - k := ht'
    have := corner_inj c (show corner c (s + 4 - t) = corner c (s + 4 - t') from h)
    omega
  have hoff : ∀ t, 0 < t → t < w.len → ∀ j : D.Idx, D.point j ≠ w.point t := by
    intro t ht0 ht j
    have ht : t < 4 - k := ht
    have := hfar (4 - t) (by omega) (by omega) j
    rw [corner_congr c (show (s + (4 - t)) % 4 = (s + 4 - t) % 4 by omega)] at this
    exact this
  have hsum := dist_add_dist hab
  have hlen : 3 ≤ dist b i + w.len := by
    show 3 ≤ dist b i + (4 - k)
    have hl := D.long
    by_contra hcon
    have hk : k = 3 := by omega
    have hd : dist b i = 1 := by omega
    have hnb : next b = i := by
      apply dist_inj b
      rw [dist_next, dist_self, hd]
      simp; omega
    have hstep := D.step b
    rw [hnb, hpb, h0] at hstep
    have hj := side_joins c (s+k)
    rw [corner_congr c (show (s+k+1) % 4 = s % 4 by omega)] at hj
    have he : D.edge b = side c (s+k) := hstep.unique hj
    exact hout k le_rfl (by omega) (he ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  obtain ⟨C', hC', -⟩ := D.arc_replace hab w hs hf hsim hoff hlen
  refine ⟨C', ?_⟩
  have hw : ∀ e, e ∈ w.edges ↔ ∃ u, k ≤ u ∧ u < 4 ∧ e = side c (s+u) := by
    intro e
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      have ht : t < 4 - k := Finset.mem_range.mp ht
      exact ⟨3 - t, by omega, by omega, side_congr c (by omega)⟩
    · rintro ⟨u, hu1, hu2, rfl⟩
      exact Finset.mem_image.mpr ⟨3 - u, Finset.mem_range.mpr (by show 3 - u < 4 - k; omega),
        side_congr c (by omega)⟩
  ext e
  rw [hC', Finset.mem_union, mem_arc_edges hab, Finset.mem_symmDiff, harc, hw,
    Cell.mem_sides_iff c s]
  constructor
  · rintro (⟨he, hna⟩ | ⟨u, hu1, hu2, rfl⟩)
    · left
      refine ⟨he, ?_⟩
      rintro ⟨u, hu, rfl⟩
      by_cases huk : u < k
      · exact hna ⟨u, huk, rfl⟩
      · exact hout u (by omega) hu he
    · right
      exact ⟨⟨u, hu2, rfl⟩, hout u hu1 hu2⟩
  · rintro (⟨he, hns⟩ | ⟨⟨u, hu, rfl⟩, hne⟩)
    · left
      refine ⟨he, ?_⟩
      rintro ⟨u, hu, rfl⟩
      exact hns ⟨u, by omega, rfl⟩
    · right
      refine ⟨u, ?_, hu, rfl⟩
      by_contra hcon
      exact hne (hin u (by omega))

/-- Flipping a cell, in terms of edges: if the sides of `c` on the cycle are `k` consecutive
sides (`1 ≤ k ≤ 3`) and the corners strictly inside the complementary run are not on the
cycle, then replacing those sides by the others gives a cycle. -/
theorem flip_edges (C : Cycle) (c : Cell) (s k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hin : ∀ t < k, side c (s+t) ∈ C.edges)
    (hout : ∀ t, k ≤ t → t < 4 → side c (s+t) ∉ C.edges)
    (hfar : ∀ t, k < t → t < 4 → ∀ j : C.Idx, C.point j ≠ corner c (s+t)) :
    ∃ C' : Cycle, C'.edges = symmDiff C.edges (Cell.sides c) := by
  have h0 := hin 0 (by omega)
  rw [Nat.add_zero] at h0
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h0
  have hstep := C.step j
  rw [hj] at hstep
  rcases hstep.endpoint (side_joins c s) with h | h
  · exact C.flip_oriented c s k hk1 hk3 j h.symm hj hin hout hfar
  · have := C.reverse.flip_oriented c s k hk1 hk3 (C.rev (next j))
      (by show C.point (C.rev (C.rev (next j))) = _; rw [rev_rev]; exact h.symm)
      (by show C.edge (prev (C.rev (C.rev (next j)))) = _; rw [rev_rev, prev_next]; exact hj)
      (by rw [reverse_edges]; exact hin)
      (by rw [reverse_edges]; exact hout)
      (by
        intro t ht1 ht2 i hi
        obtain ⟨i', hi'⟩ := (C.reverse_point_iff _).mp ⟨i, hi⟩
        exact hfar t ht1 ht2 i' hi')
    rw [reverse_edges] at this
    exact this

end Cycle
end Cutoff
