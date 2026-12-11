import Bridge.Incident

/-! Replacing an arc of a cycle by another walk with the same endpoints. -/

namespace Cutoff
open Circle

namespace Circle
variable {N : ℕ}

theorem dist_add_dist {a b : Fin N} (hab : a ≠ b) : dist a b + dist b a = N := by
  have h : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have := a.isLt
  have := b.isLt
  unfold dist
  split_ifs <;> omega

theorem not_mem_arc_self (a b : Fin N) : b ∉ arc a b := by simp

end Circle

namespace Walk

/-- The vertices of a closed walk are the points of the cycle it defines. -/
theorem points_close (p : Walk) (h hl hs) (v : Vertex) :
    (∃ k : (p.close h hl hs).Idx, (p.close h hl hs).point k = v) ↔ v ∈ p.verts := by
  simp only [Walk.verts, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, k.isLt, hk⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩

end Walk

namespace Cycle

/-- The edges of a cycle split into the two arcs between two distinct positions. -/
theorem mem_arc_edges {C : Cycle} {a b : C.Idx} (hab : a ≠ b) (e : Edge) :
    e ∈ (arc b a).image C.edge ↔ e ∈ C.edges ∧ e ∉ (arc a b).image C.edge := by
  constructor
  · rintro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    intro h'
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h'
    rw [C.edge_injective he] at hj
    exact (arc_compl hab i).mp hi hj
  · rintro ⟨h, h'⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨i, (arc_compl hab i).mpr ?_, rfl⟩
    intro hi
    exact h' (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

/-- Replace the arc from `a` to `b` by a walk `w` whose interior avoids the cycle. -/
theorem arc_replace (C : Cycle) {a b : C.Idx} (hab : a ≠ b) (w : Walk)
    (hs : w.start = C.point a) (hf : w.finish = C.point b) (hsim : w.Simple)
    (hoff : ∀ t, 0 < t → t < w.len → ∀ i : C.Idx, C.point i ≠ w.point t)
    (hlen : 3 ≤ dist b a + w.len) :
    ∃ C' : Cycle, C'.edges = (arc b a).image C.edge ∪ w.edges ∧
      ∀ v, (∃ k : C'.Idx, C'.point k = v) ↔ (v ∈ (arc b a).image C.point ∨ v ∈ w.verts) := by
  have hjoin : (C.walkArc b a).finish = w.start := by rw [walkArc_finish, hs]
  let p := (C.walkArc b a).append w hjoin
  have hclose : p.finish = p.start := by
    show ((C.walkArc b a).append w hjoin).finish = ((C.walkArc b a).append w hjoin).start
    rw [Walk.finish_append, Walk.start_append, walkArc_start, hf]
  have hsimple : p.Simple := by
    apply Walk.simple_append hjoin (C.walkArc_simple b a) hsim
    rw [walkArc_verts, Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hv'
    have ht' := Finset.mem_range.mp ht
    by_cases h0 : t = 0
    · subst h0
      have : C.point i = C.point a := he.symm.trans hs
      rw [C.simple this] at hi
      exact not_mem_arc_self b a hi
    · exact hoff t (by omega) ht' i he.symm
  refine ⟨p.close hclose hlen hsimple, ?_, ?_⟩
  · rw [Walk.edges_close]
    show ((C.walkArc b a).append w hjoin).edges = _
    rw [Walk.edges_append, walkArc_edges]
  · intro v
    rw [Walk.points_close]
    show v ∈ ((C.walkArc b a).append w hjoin).verts ↔ _
    rw [Walk.verts_append, walkArc_verts, Finset.mem_union]

end Cycle
end Cutoff
