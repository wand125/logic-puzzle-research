import Cutoff.Walk

namespace Cutoff

/-! Square frame with lower left vertex `o` and side length `s`. -/
namespace Frame

def pt (o : Vertex) (s : ℕ) (k : ℕ) : Vertex :=
  if k < s then (o.1+k, o.2)
  else if k < 2*s then (o.1+s, o.2+k-s)
  else if k < 3*s then (o.1+3*s-k, o.2+s)
  else (o.1, o.2+4*s-k)

def ed (o : Vertex) (s : ℕ) (k : ℕ) : Edge :=
  if k < s then .hor (o.1+k) o.2
  else if k < 2*s then .ver (o.1+s) (o.2+k-s)
  else if k < 3*s then .hor (o.1+3*s-k-1) (o.2+s)
  else .ver o.1 (o.2+4*s-k-1)

private theorem injective_pt (o : Vertex) {s : ℕ} (hs : 0 < s) {i j : ℕ}
    (hi : i < 4*s) (hj : j < 4*s) (eq : pt o s i = pt o s j) : i = j := by
  unfold pt at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

private theorem ed_joins (o : Vertex) {s : ℕ} (hs : 0 < s) (i : ℕ) :
    (ed o s i).Joins (pt o s i) (pt o s (i+1)) := by
  unfold ed pt Edge.Joins
  split_ifs <;> simp only [Edge.start,Edge.finish,Prod.mk.injEq,Nat.cast_add,Nat.cast_one] <;> grind

def cycle (o : Vertex) (s : ℕ) (hs : 0 < s) : Cycle where
  length := 4*s
  long := by omega
  point i := pt o s i
  simple i j he := Fin.ext (injective_pt o hs i.isLt j.isLt he)
  edge i := ed o s i
  step i := by
    have he := ed_joins o hs i.val
    unfold Circle.next
    split
    · exact he
    · have eq : pt o s (i.val+1) = pt o s 0 := by
        unfold pt; split_ifs <;> simp only [Prod.mk.injEq,Nat.cast_add,Nat.cast_one] <;> omega
      exact eq ▸ he

def Open (o : Vertex) (s : ℕ) (p : Vertex) :=
  o.1 < p.1 ∧ p.1 < o.1+s ∧ o.2 < p.2 ∧ p.2 < o.2+s

theorem point_outside (o : Vertex) {s : ℕ} (hs : 0 < s) (i : (cycle o s hs).Idx) :
    ¬ Open o s ((cycle o s hs).point i) := by
  change ¬ Open o s (pt o s i)
  unfold Open pt
  split_ifs <;> simp

theorem bottom_index {o : Vertex} {s : ℕ} (hs : 0 < s) {x : ℤ}
    (hl : o.1 < x) (hr : x < o.1 + s) : ∃ i, (cycle o s hs).point i = (x,o.2) := by
  refine ⟨⟨(x-o.1).toNat,by change _ < 4*s; omega⟩,?_⟩
  change pt o s _ = _
  simp [pt,show (x-o.1).toNat < s by omega]
  omega

theorem top_index {o : Vertex} {s : ℕ} (hs : 0 < s) {x : ℤ}
    (hl : o.1 < x) (hr : x < o.1 + s) : ∃ i, (cycle o s hs).point i = (x,o.2+s) := by
  let k := (o.1 + 3*(s:ℤ) - x).toNat
  have hk : 2*s < k ∧ k < 3*s := by dsimp [k]; omega
  refine ⟨⟨k,by change k < 4*s; omega⟩,?_⟩
  change pt o s k = _
  simp [pt,show ¬k < s by omega,show ¬k < 2*s by omega,hk.2,k]
  omega

end Frame

namespace Walk

/-- Traverse a vertical segment, in either direction. -/
def vertical (x a b : ℤ) : Walk where
  len := (b-a).natAbs
  point i := (x, if a ≤ b then a+i else a-i)
  edge i := .ver x (if a ≤ b then a+i else a-i-1)
  step i _ := by
    unfold Edge.Joins
    split_ifs <;> simp [Edge.start,Edge.finish] <;> omega

@[simp] theorem vertical_start (x a b : ℤ) : (vertical x a b).start = (x,a) := by
  simp [vertical,start]

@[simp] theorem vertical_finish (x a b : ℤ) : (vertical x a b).finish = (x,b) := by
  simp only [vertical,finish,Prod.mk.injEq,true_and]
  split <;> omega

theorem vertical_simple (x a b : ℤ) : (vertical x a b).Simple := by
  intro i _ j _ he
  change (_, if _ then _ else _) = (_, if _ then _ else _) at he
  split_ifs at he <;> simp at he <;> omega

theorem mem_vertical_verts {x a b : ℤ} {p : Vertex} :
    p ∈ (vertical x a b).verts ↔ p.1 = x ∧
      ((a ≤ p.2 ∧ p.2 < b) ∨ (b < p.2 ∧ p.2 ≤ a)) := by
  obtain ⟨px,py⟩ := p
  simp only [verts,vertical,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,hx,hy⟩
    split at hy <;> omega
  · rintro ⟨rfl,h|h⟩
    · exact ⟨(py-a).toNat,by omega,rfl,by rw [if_pos (by omega)]; omega⟩
    · exact ⟨(a-py).toNat,by omega,rfl,by rw [if_neg (by omega)]; omega⟩

theorem mem_vertical_edges {x a b : ℤ} {e : Edge} :
    e ∈ (vertical x a b).edges ↔ ∃ y, e = .ver x y ∧
      ((a ≤ y ∧ y < b) ∨ (b ≤ y ∧ y < a)) := by
  simp only [edges,vertical,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    refine ⟨_,rfl,?_⟩; split <;> omega
  · rintro ⟨y,rfl,h|h⟩
    · exact ⟨(y-a).toNat,by omega,by rw [if_pos (by omega)]; congr 1; omega⟩
    · exact ⟨(a-y-1).toNat,by omega,by rw [if_neg (by omega)]; congr 1; omega⟩

end Walk
end Cutoff
