import Bridge.Range
import Bridge.Incident

/-! Left-right mirror images, and the fact that a cycle has positive width and height. -/

namespace Cutoff
open Circle

def Vertex.mirror (p : Vertex) : Vertex := (-p.1, p.2)

def Edge.mirror : Edge → Edge
  | .hor x y => .hor (-x-1) y
  | .ver x y => .ver (-x) y

def Cell.mirror (c : Cell) : Cell := (-c.1-1, c.2)

@[simp] theorem Edge.mirror_mirror (e : Edge) : e.mirror.mirror = e := by
  cases e <;> simp [Edge.mirror]

@[simp] theorem Cell.mirror_mirror (c : Cell) : c.mirror.mirror = c := by
  simp [Cell.mirror]

theorem Cell.mirror_injective : Function.Injective Cell.mirror :=
  Function.LeftInverse.injective Cell.mirror_mirror

theorem Edge.mirror_injective : Function.Injective Edge.mirror :=
  Function.LeftInverse.injective Edge.mirror_mirror

theorem Vertex.mirror_injective : Function.Injective Vertex.mirror := by
  intro p q h
  simp only [Vertex.mirror, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

theorem Edge.joins_mirror {e : Edge} {p q : Vertex} (h : e.Joins p q) :
    e.mirror.Joins p.mirror q.mirror := by
  cases e <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Edge.Joins, Edge.mirror, Edge.start, Edge.finish, Vertex.mirror] <;> omega

theorem Cell.sides_mirror (c : Cell) : Cell.sides c.mirror = (Cell.sides c).image Edge.mirror := by
  ext e
  cases e <;> simp [Cell.sides, Cell.mirror, Edge.mirror] <;> constructor <;> intro h <;> omega

namespace Cycle

def mirror (C : Cycle) : Cycle where
  length := C.length
  long := C.long
  point i := (C.point i).mirror
  simple _ _ h := C.simple (Vertex.mirror_injective h)
  edge i := (C.edge i).mirror
  step i := Edge.joins_mirror (C.step i)

theorem edges_mirror (C : Cycle) : C.mirror.edges = C.edges.image Edge.mirror := by
  ext e
  simp [edges, mirror]

@[simp] theorem mirror_mirror_edges (C : Cycle) : C.mirror.mirror.edges = C.edges := by
  rw [edges_mirror, edges_mirror, Finset.image_image]
  simp [Function.comp_def]

theorem count_mirror (C : Cycle) (c : Cell) : C.mirror.count c.mirror = C.count c := by
  rw [count, count, edges_mirror, Cell.sides_mirror,
    ← Finset.image_inter _ _ Edge.mirror_injective,
    Finset.card_image_of_injective _ Edge.mirror_injective]

@[simp] theorem height_mirror (C : Cycle) : C.mirror.height = C.height := rfl

theorem max'_neg (s t : Finset ℤ) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : t = s.image Neg.neg) : t.max' ht = - s.min' hs := by
  subst h
  apply le_antisymm
  · apply Finset.max'_le
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact neg_le_neg (Finset.min'_le s b hb)
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_, Finset.min'_mem s hs, rfl⟩)

theorem min'_neg (s t : Finset ℤ) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : t = s.image Neg.neg) : t.min' ht = - s.max' hs := by
  subst h
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, Finset.max'_mem s hs, rfl⟩)
  · apply Finset.le_min'
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact neg_le_neg (Finset.le_max' s b hb)

@[simp] theorem width_mirror (C : Cycle) : C.mirror.width = C.width := by
  have hc : C.mirror.coords Prod.fst = (C.coords Prod.fst).image Neg.neg := by
    ext a
    simp [coords, mirror, Vertex.mirror]
  have h1 : C.mirror.hi Prod.fst = - C.lo Prod.fst := max'_neg _ _ _ _ hc
  have h2 : C.mirror.lo Prod.fst = - C.hi Prod.fst := min'_neg _ _ _ _ hc
  unfold width span
  rw [h1, h2]
  congr 1
  omega

theorem mem_coords (C : Cycle) (f : Vertex → ℤ) (j : C.Idx) : f (C.point j) ∈ C.coords f :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem next_val {N : ℕ} (i : Fin N) : (next i).val = if i.val + 1 < N then i.val + 1 else 0 := by
  unfold next
  split_ifs <;> rfl

/-- Every cycle has a horizontal step, so its bounding box has positive width. -/
theorem one_le_width (C : Cycle) : 1 ≤ C.width := by
  -- a vertex with the largest second coordinate
  have hmem : C.hi Prod.snd ∈ C.coords Prod.snd :=
    Finset.max'_mem (C.coords Prod.snd) (C.coords_nonempty Prod.snd)
  unfold coords at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  have htop : ∀ j : C.Idx, (C.point j).2 ≤ (C.point i).2 := by
    intro j
    show Prod.snd (C.point j) ≤ Prod.snd (C.point i)
    rw [hi]
    exact C.le_hi Prod.snd j
  have hpi : prev i ≠ i := by
    intro h
    have := congrArg next h
    rw [next_prev] at this
    exact next_ne (by have := C.long; omega) this.symm
  -- two different vertices with different first coordinates
  have key : ∃ j k : C.Idx, (C.point j).1 + 1 ≤ (C.point k).1 := by
    by_contra hcon
    push_neg at hcon
    have hx : ∀ j k : C.Idx, (C.point j).1 = (C.point k).1 := by
      intro j k
      have := hcon j k
      have := hcon k j
      omega
    have s1 := C.step i
    have s2 := C.step (prev i)
    rw [next_prev] at s2
    have t1 := htop (next i)
    have t2 := htop (prev i)
    have x1 := hx (next i) i
    have x2 := hx (prev i) i
    have hq : C.point (next i) = C.point (prev i) := by
      generalize C.point (next i) = a at s1 t1 x1
      generalize C.point (prev i) = b at s2 t2 x2
      generalize C.point i = p at s1 s2 t1 t2 x1 x2
      generalize C.edge i = e at s1
      generalize C.edge (prev i) = f at s2
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨p1, p2⟩ := p
      cases e <;> cases f <;>
        rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases s2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp only [Edge.start, Edge.finish, Prod.mk.injEq] at h1 h2 h3 h4 <;>
        simp only [Prod.mk.injEq] <;> simp only at t1 t2 x1 x2 <;> omega
    have := C.simple hq
    have h3 : next (next i) = i := by rw [this, next_prev]
    -- then the cycle would have length two
    have e1 := congrArg Fin.val h3
    have hl := C.long
    have hlt := i.isLt
    rw [next_val, next_val] at e1
    split_ifs at e1 <;> omega
  obtain ⟨j, k, hjk⟩ := key
  have hlo : C.lo Prod.fst ≤ (C.point j).1 := C.lo_le Prod.fst j
  have hhi : (C.point k).1 ≤ C.hi Prod.fst := C.le_hi Prod.fst k
  unfold width span
  omega

theorem one_le_height (C : Cycle) : 1 ≤ C.height := by
  have := C.swap.one_le_width
  simpa using this

end Cycle

def Puzzle.mirror (P : Puzzle) : Puzzle where
  cells := P.cells.image Cell.mirror
  label c := P.label c.mirror

@[simp] theorem Puzzle.size_mirror (P : Puzzle) : P.mirror.size = P.size :=
  Finset.card_image_of_injective _ Cell.mirror_injective

theorem oneCount_mirror (P : Puzzle) : oneCount P.mirror = oneCount P := by
  unfold oneCount Puzzle.mirror
  rw [Finset.filter_image]
  simp [Finset.card_image_of_injective _ Cell.mirror_injective]

theorem solves_mirror {P : Puzzle} {C : Cycle} (h : Solves P C) : Solves P.mirror C.mirror := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
  rw [Cycle.count_mirror]
  simpa [Puzzle.mirror] using h d hd

/-- The mirror image of a uniquely solvable puzzle is uniquely solvable. -/
theorem unique_mirror {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) :
    UniqueSolution P.mirror C.mirror := by
  refine ⟨solves_mirror h.1, ?_⟩
  intro D hD
  have h' : Solves P D.mirror := by
    intro c hc
    have hd := hD c.mirror (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    have e := D.mirror.count_mirror c
    have e' := D.count_mirror c.mirror
    rw [Cell.mirror_mirror] at e'
    rw [e']
    simpa [Puzzle.mirror] using hd
  have he := congrArg (Finset.image Edge.mirror) (h.2 D.mirror h')
  rw [← Cycle.edges_mirror, ← Cycle.edges_mirror, Cycle.mirror_mirror_edges] at he
  exact he

/-- `search_range` together with the positivity of the width. -/
theorem search_range' {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (hn : P.size ≤ 11) :
    ∃ (P' : Puzzle) (C' : Cycle),
      ((P' = P ∧ C' = C) ∨ (P' = P.swap ∧ C' = C.swap)) ∧
      UniqueSolution P' C' ∧ P'.size = P.size ∧ oneCount P' = oneCount P ∧
      1 ≤ C'.width ∧ C'.width ≤ C'.height ∧ C'.width ≤ 8 ∧ C'.width + C'.height ≤ 17 ∧
      2*(C'.width + C'.height) + 8 + oneCount P' ≤ 4*P'.size := by
  obtain ⟨P', C', h1, h2, h3, h4, h5, h6, h7, h8⟩ := search_range hu hn
  exact ⟨P', C', h1, h2, h3, h4, C'.one_le_width, h5, h6, h7, h8⟩

end Cutoff
