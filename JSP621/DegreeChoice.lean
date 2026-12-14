module
public import JSP621.DegreeReserve

/-! When three links are retained, at most two positions of the
exceptional component are lost. Both intact blocks still have contacts
on distinct retained links. -/
@[expose] public section
namespace JSP621.Score.DegreeCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K B C L : System α} {x : α}
  {c : System α → ℕ}

private theorem choose_positions {I J : Finset α} (ha : IsL3 H)
    (sl : L ⊆ links H B) (few : (positions (links H B \ L) (verts B)).card ≤ 2)
    (i : I ⊆ verts B) (j : J ⊆ verts B) (dis : Disjoint I J)
    (hi : 3 ≤ (positions (H \ B) I).card) (hj : 3 ≤ (positions (H \ B) J).card) :
    ∃ p ∈ positions (H \ B) I, ∃ q ∈ positions (H \ B) J,
      p.1 ∈ L ∧ q.1 ∈ L ∧ p.1 ≠ q.1 := by
  let F := links H B \ L
  have link : ∀ V ⊆ verts B, ∀ r ∈ positions (H \ B) V, r.1 ∈ links H B := by
    intro V sub r hr
    rw [link_positions]
    exact mem_image_of_mem _ (positions_subset _ sub hr)
  have left : ∀ V ⊆ verts B, 3 ≤ (positions (H \ B) V).card →
      ∃ p ∈ positions (H \ B) V, p.1 ∈ L := by
    intro V sub high
    by_contra! no
    have incl : positions (H \ B) V ⊆ positions F (verts B) := fun p hp =>
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨link _ sub _ hp,no p hp⟩,
        inter_subset_inter (Subset.refl _) sub (mem_sigma.mp hp).2⟩
    exact absurd (high.trans ((card_le_card incl).trans few)) (by decide)
  obtain ⟨p,hp,pe⟩ := left I i hi
  obtain ⟨q,hq,qe⟩ := left J j hj
  by_contra! no
  have eq := no p hp q hq pe qe
  have sub : positions (H \ B) I ∪ positions (H \ B) J ⊆
      positions {p.1} (verts B) ∪ positions F (verts B) := by
    intro r hr
    have mem : r ∈ incidences H B := (mem_union.mp hr).elim
      (fun h => positions_subset _ i h) (fun h => positions_subset _ j h)
    by_cases re : r.1 ∈ L
    · refine mem_union_left _ (mem_sigma.mpr ⟨mem_singleton.mpr ?_,(mem_sigma.mp mem).2⟩)
      rcases mem_union.mp hr with h|h
      · exact (no r h q hq re qe).trans eq.symm
      exact (no p hp r h pe re).symm
    exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr
      ⟨link _ (Subset.refl _) _ mem,re⟩,(mem_sigma.mp mem).2⟩)
  have sep : Disjoint (positions (H \ B) I) (positions (H \ B) J) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp dis
      (mem_inter.mp (mem_sigma.mp h).2).2 (mem_inter.mp (mem_sigma.mp k).2).2
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint sep] at h
  have le : (positions {p.1} (verts B)).card ≤ 3 := by
    rw [positions,card_sigma,sum_singleton]
    exact (card_le_card inter_subset_left).trans (ha.card3 _ (mem_sdiff.mp (mem_filter.mp (sl pe)).1).1).le
  exact absurd (hi.trans (show _ ≤ 2 from by change (positions F (verts B)).card ≤ 2 at few;omega))
    (by decide)

private theorem double_cover (h : EssentialStage H x) (s : B ⊂ H) (sc : B ⊆ del H {x})
    (co : Connected B) (cr : Critical B) (rob : Robust H) (high : value unitCost B = 3)
    (small : (incidences H B).card ≤ 7) (sl : L ⊆ links H B)
    (few : (positions (links H B \ L) (verts B)).card ≤ 2) (card : L.card = 3) :
    ∃ T, IsTauSet B T ∧ IsTransversal L T := by
  obtain ⟨Q,hq⟩ := exists_maximizing H B
  have num := h.ih B sc cr co Q hq
  have le := num.1.resolve_right (by intro h;omega)
  have bud := rob.budget s.1 hq
  have count : amount B Q ≤ 2 * Q.card := total_le_twice B Q Prod.fst Prod.snd
  unfold excess at le
  have gap2 : gap B Q = 2 := by unfold gap excess;omega
  have full := num.2 gap2
  have totalEq : amount B Q = Q.card * 2 := by
    unfold amount total
    rw [sum_congr rfl full,sum_const,smul_eq_mul]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show Q.card = 2 by omega)
  have ha : a ∈ Q := by rw [eq];simp
  have hb : b ∈ Q := by rw [eq];simp
  have va := hq.1.1 a ha
  have vb := hq.1.1 b hb
  obtain ⟨p,hp,q,hq',pe,qe,pq⟩ := choose_positions h.lin sl few va.support vb.support
    (hq.1.2 ha hb ab) (rob.intact s.1 va (full _ ha)) (rob.intact s.1 vb (full _ hb))
  have hm : ({p.1,q.1} : System α) ⊆ L := by
    exact insert_subset pe (singleton_subset_iff.mpr qe)
  have rem := card_sdiff_add_card_eq_card hm
  rw [card_pair pq,card] at rem
  obtain ⟨g,eg⟩ := card_eq_one.mp
    (show (L \ {p.1,q.1}).card = 1 by omega)
  have hg : g ∈ L \ {p.1,q.1} := by rw [eg];simp
  obtain ⟨z,hz⟩ := (mem_filter.mp (sl (mem_sdiff.mp hg).1)).2
  have st := h.step sc cr co hq
  obtain ⟨T,ht,hit⟩ := st.two_arbitrary st.pairs gap2 st.hp.1 ha hb ab (full _ ha) (full _ hb)
    (mem_inter.mp (mem_sigma.mp hp).2).2 (mem_inter.mp (mem_sigma.mp hq').2).2
    (mem_inter.mp hz).2
  refine ⟨T,ht,?_⟩
  intro l hl
  by_cases lp : l ∈ ({p.1,q.1} : System α)
  · rcases mem_insert.mp lp with rfl|lp
    · exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hit (by simp)⟩⟩
    rw [mem_singleton.mp lp]
    exact ⟨q.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hq').2).1,hit (by simp)⟩⟩
  have lg : l ∈ L \ {p.1,q.1} := mem_sdiff.mpr ⟨hl,lp⟩
  rw [eg,mem_singleton] at lg
  rw [lg]
  exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,hit (by simp)⟩⟩


theorem double (d : DegreeCut H K x c) (hc : C ∈ comps K) (two : c C = 2)
    (high : value unitCost C = 3) (small : (incidences H C).card ≤ 7) : False := by
  have cap := (d.sharp C hc).2.1.capacity
  have many := d.matching {C} (singleton_subset_iff.mpr hc) (singleton_nonempty _)
  rw [sum_singleton,singleton_biUnion] at many
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (links H C).card by omega)
  apply d.reserve hc he
  intro L sl lim _ few
  by_cases easy : L.card ≤ c C
  · exact cap _ sl easy
  have h : links H C ⊆ H \ K := fun _ hx => d.full ▸ mem_biUnion.mpr ⟨C,hc,hx⟩
  have low : (positions (links H C \ L) (verts C)).card ≤ 2 := by
    rw [positions,card_sigma]
    have le := sum_le_sum (g:=fun _ => 1) few
    rw [sum_const,smul_eq_mul,mul_one] at le
    have := card_sdiff_add_card_eq_card sl
    have := (card_le_card h).trans d.count.le
    omega
  have cs := (isClosedIn_of_mem_comps hc).1
  exact double_cover (d.first.stage d.point) (lt_of_le_of_lt cs d.strict) (cs.trans d.sub)
    (component_connected d.edges hc) (d.cr.component d.edges hc) d.rob high small sl low (by omega)
end JSP621.Score.DegreeCut
