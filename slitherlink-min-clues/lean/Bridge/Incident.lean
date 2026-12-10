import Cutoff.Walk

/-! Edges of a cycle at one of its vertices, and the reversed traversal. -/

namespace Cutoff
open Circle

namespace Edge

theorem start_ne_finish (e : Edge) : e.start ≠ e.finish := by
  cases e <;> simp [start, finish]

theorem ext_ends {e e' : Edge} (h1 : e.start = e'.start) (h2 : e.finish = e'.finish) : e = e' := by
  cases e <;> cases e' <;> simp only [start, finish, Prod.mk.injEq] at h1 h2 <;>
    first | (obtain ⟨rfl, rfl⟩ := h1; rfl) | omega

theorem no_swap {e e' : Edge} (h1 : e.start = e'.finish) (h2 : e.finish = e'.start) : False := by
  cases e <;> cases e' <;> simp only [start, finish, Prod.mk.injEq] at h1 h2 <;> omega

/-- Two edges joining the same pair of vertices are equal. -/
theorem Joins.unique {e e' : Edge} {p q : Vertex} (h : e.Joins p q) (h' : e'.Joins p q) : e = e' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ext_ends (h1.symm.trans h3) (h2.symm.trans h4)
  · exact (no_swap (h1.symm.trans h4) (h2.symm.trans h3)).elim
  · exact (no_swap (h1.symm.trans h4) (h2.symm.trans h3)).elim
  · exact ext_ends (h1.symm.trans h3) (h2.symm.trans h4)

/-- The other endpoint is determined. -/
theorem Joins.other {e : Edge} {p q q' : Vertex} (h : e.Joins p q) (h' : e.Joins p q') : q = q' := by
  have hne := e.start_ne_finish
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.symm.trans h4) hne
  · exact absurd (h3.symm.trans h2) hne
  · rw [h1, h3]

theorem Joins.ne {e : Edge} {p q : Vertex} (h : e.Joins p q) : p ≠ q := by
  have hne := e.start_ne_finish
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hne
  · rw [h1, h2]; exact hne.symm

/-- If `e` joins `p, q` and also `u, u'`, then `u` is `p` or `q`. -/
theorem Joins.endpoint {e : Edge} {p q u u' : Vertex} (h : e.Joins p q) (h' : e.Joins u u') :
    u = p ∨ u = q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl (h3.trans h1.symm)
  · exact Or.inr (h4.trans h2.symm)
  · exact Or.inr (h3.trans h1.symm)
  · exact Or.inl (h4.trans h2.symm)

end Edge

namespace Cycle
variable (C : Cycle)

/-- A cycle edge at the vertex `C.point p` is one of the two traversal edges there. -/
theorem edge_at_point {p : C.Idx} {e : Edge} {u' : Vertex} (he : e ∈ C.edges)
    (hj : e.Joins (C.point p) u') : e = C.edge p ∨ e = C.edge (prev p) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
  rcases (C.step j).endpoint hj with h | h
  · left; rw [C.simple h]
  · right; rw [C.simple h, prev_next]

/-- Following a cycle edge out of a vertex in the direction of the traversal. -/
theorem follow {p : C.Idx} {e : Edge} {u' : Vertex} (he : e ∈ C.edges)
    (hj : e.Joins (C.point p) u') (hne : e ≠ C.edge (prev p)) :
    C.edge p = e ∧ C.point (next p) = u' := by
  rcases C.edge_at_point he hj with h | h
  · subst h
    exact ⟨rfl, (C.step p).other hj⟩
  · exact absurd h hne

/-- A vertex of the cycle has a cycle edge at it. -/
theorem point_has_edge (p : C.Idx) : ∃ u', (C.edge p).Joins (C.point p) u' ∧ C.edge p ∈ C.edges :=
  ⟨_, C.step p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

/-- Index reversal. -/
def rev (i : C.Idx) : C.Idx := ⟨C.length - 1 - i.val, by have := i.isLt; omega⟩

theorem rev_rev (i : C.Idx) : C.rev (C.rev i) = i := by
  apply Fin.ext; have := i.isLt; simp [rev]; omega

theorem rev_val (i : C.Idx) : (C.rev i).val = C.length - 1 - i.val := rfl

theorem rev_next (i : C.Idx) : C.rev (next i) = prev (C.rev i) := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h1 : i.val + 1 < C.length
  · have hn : (next i).val = i.val + 1 := by simp [next, h1]
    have hr : 0 < (C.rev i).val := by rw [rev_val]; omega
    have hp : (prev (C.rev i)).val = (C.rev i).val - 1 := by simp [prev, hr]
    rw [rev_val, hn, hp, rev_val]; omega
  · have hn : (next i).val = 0 := by simp [next, h1]
    have hr : ¬ 0 < (C.rev i).val := by rw [rev_val]; omega
    have hp : (prev (C.rev i)).val = C.length - 1 := by simp [prev, hr]
    rw [rev_val, hn, hp]; omega

/-- The same cycle traversed in the opposite direction. -/
def reverse : Cycle where
  length := C.length
  long := C.long
  point i := C.point (C.rev i)
  simple i j h := by
    have := congrArg C.rev (C.simple h)
    simpa [rev_rev] using this
  edge i := C.edge (prev (C.rev i))
  step i := by
    have h := C.step (prev (C.rev i))
    rw [next_prev] at h
    have e : C.rev (next i) = prev (C.rev i) := C.rev_next i
    show (C.edge (prev (C.rev i))).Joins (C.point (C.rev i)) (C.point (C.rev (next i)))
    rw [e]
    exact h.symm

@[simp] theorem reverse_length : C.reverse.length = C.length := rfl

theorem reverse_edges : C.reverse.edges = C.edges := by
  ext e
  simp only [edges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨prev (C.rev i), rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨C.rev (next j), ?_⟩
    show C.edge (prev (C.rev (C.rev (next j)))) = C.edge j
    rw [rev_rev, prev_next]

theorem reverse_point_iff (v : Vertex) :
    (∃ i : C.reverse.Idx, C.reverse.point i = v) ↔ ∃ i : C.Idx, C.point i = v := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨C.rev i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨C.rev i, ?_⟩
    show C.point (C.rev (C.rev i)) = C.point i
    rw [rev_rev]

end Cycle
end Cutoff
