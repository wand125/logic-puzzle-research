import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases

namespace Cutoff.Circle

variable {N : ℕ}

/-- Clockwise distance in the ordered cycle of slots `0, ..., N-1`. -/
def dist (a b : Fin N) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else N - a.val + b.val

def next (i : Fin N) : Fin N :=
  if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def prev (i : Fin N) : Fin N :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨N - 1, by omega⟩

def advance (a : Fin N) (k : ℕ) (hk : k < N) : Fin N :=
  if h : a.val + k < N then ⟨a.val + k, h⟩ else ⟨a.val + k - N, by omega⟩

@[simp] theorem dist_self (i : Fin N) : dist i i = 0 := by simp [dist]

theorem dist_lt (a b : Fin N) : dist a b < N := by unfold dist; split <;> omega

@[simp] theorem dist_advance (a : Fin N) {k : ℕ} (hk : k < N) :
    dist a (advance a k hk) = k := by
  unfold advance dist
  split <;> split <;> simp_all <;> omega

theorem dist_inj (a : Fin N) {b c : Fin N} (h : dist a b = dist a c) : b = c := by
  apply Fin.ext
  unfold dist at h
  split at h <;> split at h <;> omega

@[simp] theorem advance_dist (a b : Fin N) : advance a (dist a b) (dist_lt ..) = b :=
  dist_inj a (dist_advance a _)

@[simp] theorem prev_next (i : Fin N) : prev (next i) = i := by
  apply Fin.ext
  unfold prev next
  split <;> simp
  omega

@[simp] theorem next_prev (i : Fin N) : next (prev i) = i := by
  apply Fin.ext
  unfold next prev
  split <;> simp <;> split <;> simp_all <;> omega

theorem dist_rebase (s a b : Fin N) :
    dist a b = if dist s a ≤ dist s b then dist s b - dist s a
               else N - dist s a + dist s b := by
  simp only [dist]
  split_ifs <;> omega

theorem dist_next (a i : Fin N) :
    dist a (next i) = if dist a i + 1 < N then dist a i + 1 else 0 := by
  unfold next dist
  split <;> split_ifs <;> simp_all <;> omega

/-- The edges of the oriented arc from `a` up to (and excluding) `b`,
indexed by their initial vertices. -/
def arc (a b : Fin N) : Finset (Fin N) := Finset.univ.filter (dist a · < dist a b)

@[simp] theorem mem_arc {a b i : Fin N} : i ∈ arc a b ↔ dist a i < dist a b := by
  simp [arc]

theorem arc_compl {a b : Fin N} (hab : a ≠ b) (i : Fin N) :
    i ∈ arc b a ↔ i ∉ arc a b := by
  have hn : dist a b ≠ 0 := fun h => hab (dist_inj a (by simpa using h.symm))
  have := dist_lt a i
  have := dist_lt a b
  simp only [mem_arc, dist_rebase a b i, dist_rebase a b a, dist_self]
  split_ifs <;> omega

/-- Last member of a nonempty set at or before a slot in cyclic order. -/
noncomputable def owner (s : Finset (Fin N)) (hs : s.Nonempty) (i : Fin N) : Fin N :=
  (Finset.exists_min_image s (fun j => dist j i) hs).choose

theorem owner_mem (s : Finset (Fin N)) (hs : s.Nonempty) (i : Fin N) :
    owner s hs i ∈ s :=
  (Finset.exists_min_image s (fun j => dist j i) hs).choose_spec.1

theorem owner_min (s : Finset (Fin N)) (hs : s.Nonempty) (i : Fin N) {j : Fin N}
    (hj : j ∈ s) : dist (owner s hs i) i ≤ dist j i :=
  (Finset.exists_min_image s (fun j => dist j i) hs).choose_spec.2 j hj

@[simp] theorem owner_self {s : Finset (Fin N)} (hs : s.Nonempty) {i : Fin N} (hi : i ∈ s) :
    owner s hs i = i := by
  have h := owner_min s hs i hi
  simp only [dist_self] at h
  apply Fin.ext
  unfold dist at h
  split at h <;> omega

/-- The first member strictly after `a`. Uses `a` itself only for a singleton. -/
noncomputable def following (s : Finset (Fin N)) (hs : s.Nonempty) (a : Fin N) : Fin N :=
  (Finset.exists_min_image s (fun j => dist (next a) j) hs).choose

theorem following_mem (s : Finset (Fin N)) (hs : s.Nonempty) (i : Fin N) :
    following s hs i ∈ s :=
  (Finset.exists_min_image s (fun j => dist (next i) j) hs).choose_spec.1

theorem following_min (s : Finset (Fin N)) (hs : s.Nonempty) (i : Fin N)
    {j : Fin N} (hj : j ∈ s) :
    dist (next i) (following s hs i) ≤ dist (next i) j :=
  (Finset.exists_min_image s (fun j => dist (next i) j) hs).choose_spec.2 j hj

theorem dist_from_next (a i : Fin N) :
    dist (next a) i = if dist a i = 0 then N-1 else dist a i - 1 := by
  unfold dist next
  split <;> split_ifs <;> simp_all <;> omega

theorem dist_pos {a b : Fin N} (hab : a ≠ b) : 0 < dist a b := by
  have h : dist a b ≠ 0 := fun h => hab (dist_inj a (by simpa using h.symm))
  omega

theorem next_ne {a : Fin N} (h : 1 < N) : next a ≠ a := by
  intro e
  have := congrArg Fin.val e
  unfold next at this
  split at this <;> simp_all
  omega

theorem following_ne {s : Finset (Fin N)} (hs : 1 < s.card) (i : Fin N) :
    following s (Finset.card_pos.mp (by omega)) i ≠ i := by
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hs i
  intro h
  have hm := following_min s (Finset.card_pos.mp (by omega)) i hj
  rw [h, dist_from_next, dist_from_next] at hm
  have := dist_lt i j
  have := dist_pos hji.symm
  simp [dist_self, Nat.ne_of_gt ‹0 < dist i j›] at hm
  omega

/-- An edge belongs to exactly the arc starting at its preceding contact. -/
theorem owner_eq_iff {s : Finset (Fin N)} (hs : 1 < s.card) {a i : Fin N} (ha : a ∈ s) :
    owner s (Finset.card_pos.mp (by omega)) i = a ↔
      i ∈ arc a (following s (Finset.card_pos.mp (by omega)) a) := by
  let sn : s.Nonempty := Finset.card_pos.mp (by omega)
  let b := following s sn a
  let p := owner s sn i
  have hb : b ∈ s := following_mem .. 
  have hp : p ∈ s := owner_mem ..
  have hab : 0 < dist a b := dist_pos (following_ne hs a).symm
  have db := dist_lt a b
  have di := dist_lt a i
  have dp := dist_lt a p
  have hmin : dist p i ≤ dist a i := owner_min s sn i ha
  have hminb : dist p i ≤ dist b i := owner_min s sn i hb
  have hn : dist (next a) b ≤ dist (next a) p := following_min s sn a hp
  rw [mem_arc]
  change p = a ↔ dist a i < dist a b
  constructor
  · rintro rfl
    rw [dist_rebase p b i] at hminb
    split at hminb <;> omega
  · intro hi
    by_contra h
    have hp' : 0 < dist a p := dist_pos (Ne.symm h)
    rw [dist_from_next, dist_from_next] at hn
    simp [Nat.ne_of_gt hab, Nat.ne_of_gt hp'] at hn
    rw [dist_rebase a p i] at hmin
    split at hmin <;> omega

theorem following_at_end {s : Finset (Fin N)} (hs : 1 < s.card) {i : Fin N}
    (h : next i ∈ s) :
    following s (Finset.card_pos.mp (by omega)) (owner s (Finset.card_pos.mp (by omega)) i) =
      next i := by
  let sn : s.Nonempty := Finset.card_pos.mp (by omega)
  let a := owner s sn i
  let b := following s sn a
  have ha : a ∈ s := owner_mem .. 
  have hi : dist a i < dist a b := mem_arc.mp ((owner_eq_iff hs ha).mp rfl)
  have db := dist_lt a b
  have hn : dist (next a) b ≤ dist (next a) (next i) := following_min s sn a h
  have hsuc : dist a (next i) = dist a i + 1 := by rw [dist_next, if_pos (by omega)]
  have hpos : 0 < dist a b := by omega
  rw [dist_from_next, dist_from_next, hsuc] at hn
  simp [Nat.ne_of_gt hpos] at hn
  apply dist_inj a
  change dist a b = _
  omega

theorem following_inj {s : Finset (Fin N)} (hs : 1 < s.card) {a b : Fin N}
    (ha : a ∈ s) (hb : b ∈ s) (he : following s (Finset.card_pos.mp (by omega)) a =
      following s (Finset.card_pos.mp (by omega)) b) : a = b := by
  let sn : s.Nonempty := Finset.card_pos.mp (by omega)
  let j := following s sn a
  have last (z : Fin N) (hz : z ∈ s) (q : following s sn z = j) :
      owner s sn (prev j) = z := by
    apply (owner_eq_iff hs hz).2
    rw [mem_arc]
    change dist z (prev j) < dist z (following s sn z)
    rw [q]
    have hpos : 0 < dist z j := by rw [← q]; exact dist_pos (following_ne hs z).symm
    have hh := dist_next z (prev j)
    rw [next_prev] at hh
    split at hh <;> omega
  exact (last a ha rfl).symm.trans (last b hb he.symm)

end Cutoff.Circle
