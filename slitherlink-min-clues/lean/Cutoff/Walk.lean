import Cutoff.Contacts

namespace Cutoff

open Circle

/-- A finite grid walk. Only indices up to `len` (points), respectively below
`len` (edges), are read. Half-open supports make concatenation disjoint. -/
structure Walk where
  len : ℕ
  point : ℕ → Vertex
  edge : ℕ → Edge
  step : ∀ i, i < len → (edge i).Joins (point i) (point (i+1))

namespace Walk

def start (p : Walk) := p.point 0
def finish (p : Walk) := p.point p.len
def verts (p : Walk) := (Finset.range p.len).image p.point
def edges (p : Walk) := (Finset.range p.len).image p.edge
def Simple (p : Walk) := ∀ i < p.len, ∀ j < p.len, p.point i = p.point j → i = j

def append (p q : Walk) (h : p.finish = q.start) : Walk where
  len := p.len + q.len
  point i := if i < p.len then p.point i else q.point (i-p.len)
  edge i := if i < p.len then p.edge i else q.edge (i-p.len)
  step i hi := by
    by_cases h₁ : i < p.len
    · simp only [if_pos h₁]
      split
      · exact p.step i h₁
      · have h₂ : i+1 = p.len := by omega
        simpa [h₂, Nat.sub_self, ← show p.point p.len = q.point 0 from h] using p.step i h₁
    · have h₂ : ¬i+1 < p.len := by omega
      simp only [if_neg h₁, if_neg h₂]
      have he : i+1-p.len = i-p.len+1 := by omega
      rw [he]
      exact q.step _ (by omega)

@[simp] theorem start_append (p q : Walk) (h) : (append p q h).start = p.start := by
  by_cases hp : 0 < p.len
  · simp [append, start, hp]
  · have hh : p.len = 0 := by omega
    simpa [append,start,finish,hh] using h.symm

@[simp] theorem finish_append (p q : Walk) (h) : (append p q h).finish = q.finish := by
  simp [append,finish]

private theorem image_parts {α : Type} [DecidableEq α] (m n : ℕ) (f g : ℕ → α) :
    ((Finset.range (m+n)).image (fun i => if i < m then f i else g (i-m))) =
    (Finset.range m).image f ∪ (Finset.range n).image g := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩; split
    · exact Or.inl ⟨i,by omega,rfl⟩
    · exact Or.inr ⟨i-m,by omega,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨i,by omega,if_pos hi⟩
    · exact ⟨m+i,by omega,by simp [Nat.not_lt_of_ge (Nat.le_add_right m i)]⟩

@[simp] theorem verts_append (p q : Walk) (h) : (append p q h).verts = p.verts ∪ q.verts :=
  image_parts .. 

@[simp] theorem edges_append (p q : Walk) (h) : (append p q h).edges = p.edges ∪ q.edges :=
  image_parts ..

theorem simple_append {p q : Walk} (h) (hp : p.Simple) (hq : q.Simple)
    (hd : Disjoint p.verts q.verts) : (p.append q h).Simple := by
  intro i hi j hj he
  change i < p.len + q.len at hi
  change j < p.len + q.len at hj
  change (if i < p.len then _ else _) = (if j < p.len then _ else _) at he
  split at he <;> split at he
  · exact hp _ (by omega) _ (by omega) he
  · exact False.elim (Finset.disjoint_left.mp hd
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
      (Finset.mem_image.mpr ⟨j-p.len,Finset.mem_range.mpr (by omega),he.symm⟩))
  · exact False.elim (Finset.disjoint_left.mp hd
      (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
      (Finset.mem_image.mpr ⟨i-p.len,Finset.mem_range.mpr (by omega),he⟩))
  · have := hq (i-p.len) (by omega) (j-p.len) (by omega) he
    omega

def close (p : Walk) (h : p.finish = p.start) (hl : 3 ≤ p.len) (hs : p.Simple) : Cycle where
  length := p.len
  long := hl
  point i := p.point i
  simple i j e := Fin.ext (hs _ i.isLt _ j.isLt e)
  edge i := p.edge i
  step i := by
    have hh := p.step i i.isLt
    unfold next
    split
    · exact hh
    · have he : (i:ℕ)+1 = p.len := by omega
      simpa only [he, show p.point p.len = p.point 0 from h] using hh

@[simp] theorem edges_close (p : Walk) (h hl hs) : (p.close h hl hs).edges = p.edges := by
  ext e
  simp only [Cycle.edges,edges,close,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,i.isLt,hi⟩, fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

end Walk

namespace Circle

def go (a : Fin N) (i : ℕ) : Fin N := if hi : i < N then advance a i hi else a

@[simp] theorem dist_go (a : Fin N) {i : ℕ} (hi : i < N) : dist a (go a i) = i := by
  simp [go,hi]

@[simp] theorem go_dist (a b : Fin N) : go a (dist a b) = b := by simp [go,dist_lt]

@[simp] theorem go_zero (a : Fin N) : go a 0 = a := by
  apply dist_inj a
  rw [dist_go a (Nat.zero_lt_of_lt a.isLt), dist_self]

theorem next_go (a : Fin N) (i : ℕ) (hi : i+1 < N) : next (go a i) = go a (i+1) := by
  apply dist_inj a
  simp [dist_next, dist_go _ (show i < N by omega),hi]

end Circle

namespace Cycle

def walkArc (C : Cycle) (a b : C.Idx) : Walk where
  len := dist a b
  point i := C.point (go a i)
  edge i := C.edge (go a i)
  step i hi := by
    have hh := C.step (go a i)
    exact next_go a i (by have := dist_lt a b; omega) ▸ hh

@[simp] theorem walkArc_start (C : Cycle) (a b : C.Idx) : (C.walkArc a b).start = C.point a := by
  simp [walkArc,Walk.start]

@[simp] theorem walkArc_finish (C : Cycle) (a b : C.Idx) : (C.walkArc a b).finish = C.point b := by
  simp [walkArc,Walk.finish]

theorem walkArc_simple (C : Cycle) (a b : C.Idx) : (C.walkArc a b).Simple := by
  intro i hi j hj he
  have h := congrArg (dist a) (C.simple he)
  have h' := dist_lt a b
  change i < dist a b at hi
  change j < dist a b at hj
  simpa [dist_go _ (show i < C.length by omega), dist_go _ (show j < C.length by omega)]
    using h

private theorem arc_image {α : Type} [DecidableEq α] {N : ℕ} (a b : Fin N) (f : Fin N → α) :
    (Finset.range (dist a b)).image (fun i => f (go a i)) = (arc a b).image f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, mem_arc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨go a i, by simpa [dist_go _ (hi.trans (dist_lt ..))] using hi, rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨dist a j,hj,by simp⟩

@[simp] theorem walkArc_verts (C : Cycle) (a b : C.Idx) :
    (C.walkArc a b).verts = (arc a b).image C.point := arc_image ..

@[simp] theorem walkArc_edges (C : Cycle) (a b : C.Idx) :
    (C.walkArc a b).edges = (arc a b).image C.edge := arc_image ..

end Cycle
end Cutoff
