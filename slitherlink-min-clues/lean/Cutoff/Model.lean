import Cutoff.Circle
import Mathlib.Data.Finset.Prod

namespace Cutoff

abbrev Vertex := ℤ × ℤ
/-- A cell is indexed by its lower left vertex. -/
abbrev Cell := ℤ × ℤ

/-- Each unoriented unit grid edge has exactly one of these names. -/
inductive Edge
  | hor (x y : ℤ)
  | ver (x y : ℤ)
  deriving DecidableEq

namespace Edge

def start : Edge → Vertex
  | hor x y | ver x y => (x, y)

def finish : Edge → Vertex
  | hor x y => (x+1, y)
  | ver x y => (x, y+1)

def Joins (e : Edge) (p q : Vertex) : Prop :=
  (p = e.start ∧ q = e.finish) ∨ (q = e.start ∧ p = e.finish)

def swap : Edge → Edge
  | hor x y => ver y x
  | ver x y => hor y x

@[simp] theorem swap_swap (e : Edge) : e.swap.swap = e := by cases e <;> rfl

theorem joins_swap {e : Edge} {p q : Vertex} (h : e.Joins p q) :
    e.swap.Joins p.swap q.swap := by
  cases e <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Joins, swap, start, finish]

theorem Joins.symm {e : Edge} {p q : Vertex} (h : e.Joins p q) : e.Joins q p := Or.symm h

theorem Joins.x_step {e : Edge} {p q : Vertex} (h : e.Joins p q) :
    p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 := by
  cases e <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [start, finish] <;> omega

theorem Joins.right_of_lt {e : Edge} {p q : Vertex} (h : e.Joins p q) (hlt : p.1 < q.1) :
    q = (p.1+1, p.2) := by
  cases e <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [start, finish]

end Edge

namespace Cell

def sides (c : Cell) : Finset Edge :=
  {.hor c.1 c.2, .hor c.1 (c.2+1), .ver c.1 c.2, .ver (c.1+1) c.2}

theorem sides_swap (c : Cell) : sides c.swap = (sides c).image Edge.swap := by
  ext e
  simp [sides, Edge.swap]
  tauto

end Cell

/-- A cyclic traversal with no repeated vertex. Position `i` names the edge
from that position to its successor, including the closing edge. -/
structure Cycle where
  length : ℕ
  long : 3 ≤ length
  point : Fin length → Vertex
  simple : Function.Injective point
  edge : Fin length → Edge
  step : ∀ i, (edge i).Joins (point i) (point (Circle.next i))

namespace Cycle

abbrev Idx (C : Cycle) := Fin C.length

theorem edge_injective (C : Cycle) : Function.Injective C.edge := by
  intro i j he
  have hi := C.step i
  have hj := C.step j
  rw [← he] at hj
  rcases hi with ⟨hi, hi'⟩ | ⟨hi', hi⟩ <;> rcases hj with ⟨hj,hj'⟩ | ⟨hj',hj⟩
  all_goals first | exact C.simple (hi.trans hj.symm) | skip
  all_goals
    have h₁ := C.simple (hi.trans hj'.symm)
    have h₂ := C.simple (hi'.trans hj.symm)
    have e₁ := congrArg Fin.val h₁
    have e₂ := congrArg Fin.val h₂
    have := C.long
    unfold Circle.next at e₁ e₂
    split at e₁ <;> split at e₂ <;> simp_all <;> omega

def edges (C : Cycle) : Finset Edge := Finset.univ.image C.edge

def old (C : Cycle) (c : Cell) : Finset C.Idx :=
  Finset.univ.filter (fun i => C.edge i ∈ Cell.sides c)

/-- Number of the four sides belonging to the loop. -/
def count (C : Cycle) (c : Cell) : ℕ := (C.edges ∩ Cell.sides c).card

theorem old_card (C : Cycle) (c : Cell) : (C.old c).card = C.count c := by
  have eq : (C.old c).image C.edge = C.edges ∩ Cell.sides c := by
    ext e
    simp [old, edges]
    aesop
  rw [count, ← eq, Finset.card_image_of_injective _ C.edge_injective]

/-- The ray from the cell centre to the right crosses exactly these vertical
edges. Odd crossing parity is the interior of the simple lattice polygon. -/
def Inside (C : Cycle) (c : Cell) : Prop := by
  classical
  exact Odd (C.edges.filter (fun | .ver x y => c.1 < x ∧ y = c.2 | .hor .. => False)).card

def coords (C : Cycle) (f : Vertex → ℤ) : Finset ℤ := Finset.univ.image (fun i => f (C.point i))

theorem coords_nonempty (C : Cycle) (f : Vertex → ℤ) : (C.coords f).Nonempty := by
  have := C.long
  exact ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩

def lo (C : Cycle) (f : Vertex → ℤ) := (C.coords f).min' (C.coords_nonempty f)
def hi (C : Cycle) (f : Vertex → ℤ) := (C.coords f).max' (C.coords_nonempty f)

def span (C : Cycle) (f : Vertex → ℤ) : ℕ := (C.hi f - C.lo f).toNat
def width (C : Cycle) := C.span Prod.fst
def height (C : Cycle) := C.span Prod.snd

/-- The actual cells of the tight axis-aligned box. The upper vertex lines
are excluded when enumerating the lower left corners of cells. -/
def boundingBox (C : Cycle) : Finset Cell :=
  (Finset.Ico (C.lo Prod.fst) (C.hi Prod.fst)).product
    (Finset.Ico (C.lo Prod.snd) (C.hi Prod.snd))

theorem card_boundingBox (C : Cycle) : C.boundingBox.card = C.width * C.height := by
  simp [boundingBox, width, height, span, Int.card_Ico]

def swap (C : Cycle) : Cycle where
  length := C.length
  long := C.long
  point i := (C.point i).swap
  simple _ _ h := C.simple (by simpa using congrArg Prod.swap h)
  edge i := (C.edge i).swap
  step i := Edge.joins_swap (C.step i)

@[simp] theorem swap_swap (C : Cycle) : C.swap.swap = C := by cases C; simp [swap, Edge.swap_swap]

@[simp] theorem width_swap (C : Cycle) : C.swap.width = C.height := rfl

@[simp] theorem count_swap (C : Cycle) (c : Cell) : C.swap.count c.swap = C.count c := by
  rw [← old_card, ← old_card]
  apply congrArg Finset.card
  unfold old
  apply Finset.filter_congr
  intro i _
  rw [Cell.sides_swap, Finset.mem_image]
  change (∃ e ∈ c.sides, e.swap = (C.edge i).swap) ↔ C.edge i ∈ c.sides
  exact ⟨fun ⟨e,he,hs⟩ => (by simpa using congrArg Edge.swap hs) ▸ he,
         fun h => ⟨_, h, rfl⟩⟩

end Cycle

inductive Clue | one | two deriving DecidableEq

def Clue.value : Clue → ℕ | .one => 1 | .two => 2

/-- Finite partial map. The label function is consulted only on its support. -/
structure Puzzle where
  cells : Finset Cell
  label : Cell → Clue

def Puzzle.size (P : Puzzle) := P.cells.card

def Puzzle.clueAt (P : Puzzle) (c : Cell) : Option Clue :=
  if c ∈ P.cells then some (P.label c) else none

def Solves (P : Puzzle) (C : Cycle) : Prop := ∀ c ∈ P.cells, C.count c = (P.label c).value

theorem solves_iff_clueAt (P : Puzzle) (C : Cycle) :
    Solves P C ↔ ∀ c k, P.clueAt c = some k → C.count c = k.value := by
  constructor
  · intro h c k hk
    by_cases hc : c ∈ P.cells
    · simp [Puzzle.clueAt, hc] at hk
      exact hk ▸ h c hc
    · simp [Puzzle.clueAt, hc] at hk
  · intro h c hc
    exact h c _ (by simp [Puzzle.clueAt, hc])

/-- Competitors may use any integer coordinates. Equality of undirected edge
sets identifies the two orientations and every choice of starting point. -/
def UniqueSolution (P : Puzzle) (C : Cycle) : Prop :=
  Solves P C ∧ ∀ D : Cycle, Solves P D → D.edges = C.edges

def Puzzle.swap (P : Puzzle) : Puzzle where
  cells := P.cells.image Prod.swap
  label c := P.label c.swap

@[simp] theorem Puzzle.size_swap (P : Puzzle) : P.swap.size = P.size :=
  Finset.card_image_of_injective _ Prod.swap_injective

theorem unique_swap {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) :
    UniqueSolution P.swap C.swap := by
  constructor
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    simpa [Puzzle.swap] using h.1 d hd
  · intro D hD
    have h' : Solves P D.swap := by
      intro c hc
      have hd := hD c.swap (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
      simpa [Puzzle.swap] using (D.swap.count_swap c).symm.trans (by simpa using hd)
    have he := congrArg (Finset.image Edge.swap) (h.2 D.swap h')
    simpa [Cycle.edges, Cycle.swap, Finset.image_image, Function.comp_def] using he

end Cutoff
