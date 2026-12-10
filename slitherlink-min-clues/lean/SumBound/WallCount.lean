import SumBound.Walls
import Mathlib.Data.Finset.Sum

namespace Cutoff
open Circle Cycle

namespace Wall

theorem missing_slot {P : Puzzle} {C : Cycle} (W : Wall C) (hu : UniqueSolution P C)
    (empty : ∀ c ∈ P.cells, c.1 ≠ W.b) :
    ∃ p ∈ marked P C \ live P C (Finset.card_pos.mp (by have := two_marks hu; omega)),
      (C.point (next p)).1 = W.x := by
  classical
  obtain ⟨E⟩ := W.ends
  let y := E.low
  have bot : Edge.ver W.x y ∈ C.edges := E.bottom
  obtain ⟨j,_,ej⟩ := Finset.mem_image.mp bot
  have hcell := (W.marked_wall hu empty ej).1
  obtain ⟨v,hv⟩ := (end_vertices bot).2
  change C.point v = (W.x,y+1) at hv
  have top : Edge.ver W.x (y+1) ∈ C.edges := by
    by_contra no
    have both : Edge.hor W.a (y+1) ∈ C.edges ∧ Edge.ver W.x (y+1-1) ∈ C.edges := by
      apply two_options (p := v)
      intro e he
      rcases W.wall_options hv he with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (no (h ▸ incident_used he)).elim
    have sub : ({Edge.hor W.a y, Edge.hor W.a (y+1), Edge.ver W.x y} : Finset Edge) ⊆
        C.edges ∩ Cell.sides (W.a,y) := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact Finset.mem_inter.mpr ⟨E.foot,by simp [Cell.sides]⟩
      · exact Finset.mem_inter.mpr ⟨both.1,by simp [Cell.sides]⟩
      · exact Finset.mem_inter.mpr ⟨bot,by rcases W.dir with ⟨_,a,_,_⟩|⟨_,a,_,_⟩ <;> simp [Cell.sides,a]⟩
    have bound := Finset.card_le_card sub
    change _ ≤ C.count (W.a,y) at bound
    rw [hu.1 _ hcell] at bound
    cases lab : P.label (W.a,y) <;> simp [lab,Clue.value] at bound
  obtain ⟨p,pt,two⟩ := consecutive_at (v := (W.x,y+1)) (by simp : Edge.ver W.x y ≠ .ver W.x (y+1))
    bot top (Or.inr rfl) (Or.inl rfl)
  have n : next p ∉ C.contacts := between_not_contact pt (end_vertices bot).1 (end_vertices top).2
    (by omega) (by omega)
  have info {t : C.Idx} (edge : C.edge t = .ver W.x y ∨ C.edge t = .ver W.x (y+1)) :
      ∃ c ∈ P.cells, t ∈ C.old c ∧ ∀ i, i ∉ C.rays c := by
    rcases edge with e|e
    · have hc := W.marked_wall hu empty e
      exact ⟨_, hc.1,hc.2,W.inner_no_ray E bot⟩
    · have hc := W.marked_wall hu empty e
      exact ⟨_, hc.1,hc.2,W.inner_no_ray E top⟩
  obtain ⟨a,ha,pa,na⟩ := info (t := p) (by tauto)
  obtain ⟨b,hb,pb,nb⟩ := info (t := next p) (by tauto)
  have pm := mem_marked.mpr ⟨a,ha,pa⟩
  refine ⟨p,Finset.mem_sdiff.mpr ⟨pm,?_⟩,congrArg Prod.fst pt⟩
  intro alive
  obtain ⟨i,hi,r|r⟩ := (Finset.mem_filter.mp alive).2
  · rcases singleton_slot _ (mem_marked.mpr ⟨b,hb,pb⟩) r with eq|z|z
    · exact n (eq ▸ hi)
    · have := z a ha
      rw [show gain C a i = 0 from if_neg (na i),show bit (p ∈ C.old a) = 1 from if_pos pa] at this
      contradiction
    · have := z b hb
      rw [show gain C b i = 0 from if_neg (nb i),show bit (next p ∈ C.old b) = 1 from if_pos pb] at this
      contradiction
  · obtain ⟨c,_,_,u,v,_,_⟩ := r
    rw [old_of_edge] at u v
    rcases two with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,Cell.sides] at u v <;> omega

end Wall

theorem axis_with_walls {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    C.contacts.card + 2 ≤ (marked P C).card + (roots P C).card +
      (paired P C).card + 2*(sharedHor P C).card := by
  classical
  let mn : (marked P C).Nonempty := Finset.card_pos.mp (by have := two_marks hu; omega)
  let M := marked P C \ live P C mn
  let H := roots P C \ rootHits P C
  have get (W : Wall C) : ∃ k ∈ M.disjSum H, (match k with
      | .inl p => (C.point (next p)).1 = W.x
      | .inr c => c.1 = W.b) := by
    by_cases any : ∃ c ∈ P.cells, c.1 = W.b
    · let outer := P.cells.filter (fun c => c.1 = W.b)
      have non : outer.Nonempty := by
        obtain ⟨c,hc,hx⟩ := any
        exact ⟨c,Finset.mem_filter.mpr ⟨hc,hx⟩⟩
      obtain ⟨c,hc,low⟩ := Finset.exists_min_image outer Prod.snd non
      obtain ⟨mem,hx⟩ := Finset.mem_filter.mp hc
      obtain ⟨hard,miss⟩ := W.outer_coupon hu.1 mem hx
      have root : c ∈ roots P C := by
        apply Finset.mem_filter.mpr
        refine ⟨hard,?_⟩
        intro paired'
        have below := (Finset.mem_filter.mp paired').2.1
        have other := (Finset.mem_filter.mp below).1
        obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp other
        have eq' : d = (c.1,c.2-1) := by simpa using congrArg Prod.swap eq
        rw [eq'] at hd
        have no := low (c.1,c.2-1) (Finset.mem_filter.mpr ⟨hd,hx⟩)
        dsimp at no; omega
      exact ⟨Sum.inr c,Finset.inr_mem_disjSum.mpr (Finset.mem_sdiff.mpr
        ⟨root,fun h => miss (Finset.mem_filter.mp h).2⟩),hx⟩
    · obtain ⟨p,hp,eq⟩ := W.missing_slot hu (fun c hc hx => any ⟨c,hc,hx⟩)
      exact ⟨Sum.inl p,Finset.inl_mem_disjSum.mpr hp,eq⟩
  obtain ⟨p,hp,ep⟩ := get (Wall.left C)
  obtain ⟨q,hq,eq⟩ := get (Wall.right C)
  obtain ⟨e⟩ := (Wall.left C).ends
  obtain ⟨i,hi⟩ := e.innerLow
  have maxx := C.le_hi Prod.fst i
  rw [hi] at maxx
  change C.lo Prod.fst + 1 ≤ C.hi Prod.fst at maxx
  have ne : p ≠ q := by
    rintro rfl
    cases p with
    | inl v =>
      change (C.point (next v)).1 = C.lo Prod.fst at ep
      change (C.point (next v)).1 = C.hi Prod.fst at eq
      omega
    | inr c =>
      change c.1 = C.lo Prod.fst-1 at ep
      change c.1 = C.hi Prod.fst at eq
      omega
  have size := Finset.one_lt_card.mpr ⟨p,hp,q,hq,ne⟩
  rw [Finset.card_disjSum] at size
  have subM : live P C mn ⊆ marked P C := Finset.filter_subset _ _
  have subH : rootHits P C ⊆ roots P C := Finset.filter_subset _ _
  have partsM : M.card + (live P C mn).card = (marked P C).card := Finset.card_sdiff_add_card_eq_card subM
  have partsH : H.card + (rootHits P C).card = (roots P C).card := Finset.card_sdiff_add_card_eq_card subH
  have axis := axis_count hu
  omega

end Cutoff
