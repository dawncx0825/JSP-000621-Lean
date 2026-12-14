module
public import JSP621.ThreeCharges

/-! Geometry of the last three-link case of §4.1. The two singleton
positions are precisely the ends of the removed block. The remaining
link avoids the intact block supplying these two positions. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)}
  {p q r : Position α} {f : Finset α} {x y : α}

theorem Valid.one_outside (ha : Valid O H a) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hf : f ∈ a.1) (hx : x ∈ f) (hn : x ∉ a.2) (hy : y ∈ f) (hn' : y ∉ a.2) :
    x = y := by
  have := card_sdiff_add_card_inter f a.2
  have := h3 _ (ha.2.1 hf)
  have := ha.two_inside hf
  exact card_le_one.mp (show (f \ a.2).card ≤ 1 by omega) _
    (mem_sdiff.mpr ⟨hx,hn⟩) _ (mem_sdiff.mpr ⟨hy,hn'⟩)

/-- The surviving link outside the six base edges may be either the
unique extra edge or one redundant edge of the ordinary exterior. -/
structure MixedEnds (H K : System α) (a b : Occ α) (f : Finset α)
    (P Q : Finset (Occ α)) (D : Occ α → Finset (Position α)) : Prop where
  h : ThreeBoundary H K a P Q D
  hb : b ∈ Q
  full : score K b.1 b.2 = 2
  ends_inside : verts a.1 \ a.2 ⊆ b.2
  separate : Disjoint a.2 b.2
  extra : f ∈ H \ K
  outside : f ∉ a.1
  split : H \ K = insert f a.1
  avoids : Disjoint f b.2
  covered : ∀ z ∈ f ∩ verts K, ∃ c ∈ Q, c ≠ b ∧ score K c.1 c.2 = 1 ∧ z ∈ c.2

theorem ThreeBoundary.geometry (h : ThreeBoundary H K a P Q D)
    (mix : MixedCharges K Q D) : ∃ b f, MixedEnds H K a b f P Q D := by
  obtain ⟨b,hb,p,hp,q,hq,hpq,sb,f,hfp,hfq,others⟩ := mix
  have hD : D b = {p,q} := by
    have hsub := insert_subset hp (singleton_subset_iff.mpr hq)
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair (show p ≠ q from fun h => hpq (h ▸ rfl))]
    exact (h.pay _ hb).2.trans sb.le
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.st.ha.1.card3 _ he).le
  have ht : ∀ z ∈ incidences H K \ D b, z.1 = f := by
    intro z hz
    obtain ⟨hz,no⟩ := mem_sdiff.mp hz
    rw [← h.paid] at hz
    obtain ⟨c,hc,hm⟩ := mem_biUnion.mp hz
    exact (others c hc (fun e => no (e ▸ hm)) _ hm).1
  have sub : D b ⊆ incidences H K := by
    rw [← h.paid]
    exact fun _ hz => mem_biUnion.mpr ⟨b,hb,hz⟩
  have hn : 2 ≤ (incidences H K \ D b).card := by
    have := h.three
    have := h.cut.pos_eq
    have := h.cut.links_eq
    have := h.pos
    have := card_sdiff_add_card_eq_card sub
    have := (h.pay _ hb).2
    omega
  have hnA : ∀ z ∈ incidences H K, z.2 ∉ a.2 := fun _ hz =>
    (mem_sdiff.mp (h.cut.verts_eq ▸ point_mem hz : _ ∈ verts H \ a.2)).2
  have out : f ∉ a.1 := by
    intro hf
    have hsmall : (incidences H K \ D b).card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz w hw
      have hz' := (mem_sdiff.mp hz).1
      have hw' := (mem_sdiff.mp hw).1
      have zf : z.2 ∈ f := ht z hz ▸ (mem_inter.mp (mem_sigma.mp hz').2).1
      have wf : w.2 ∈ f := ht w hw ▸ (mem_inter.mp (mem_sigma.mp hw').2).1
      have hzw := h.valid.one_outside h3 hf zf (hnA _ hz') wf (hnA _ hw')
      exact Sigma.ext ((ht _ hz).trans (ht _ hw).symm) (heq_of_eq hzw)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (incidences H K \ D b).card by omega)
  have hf : f ∈ H \ K := ht z hz ▸ (mem_sigma.mp (mem_sdiff.mp hz).1).1
  have hbase : a.1 ⊆ H \ K := by
    intro e he
    refine mem_sdiff.mpr ⟨h.valid.2.1 he,fun hm => ?_⟩
    have := h.valid.two_inside he
    rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp (h.sub hm)).2,card_empty] at this
    omega
  have heq : H \ K = insert f a.1 := by
    apply (eq_of_subset_of_card_le (insert_subset hf hbase) ?_).symm
    rw [card_insert_of_notMem out,h.valid.six]
    have := h.three
    have := h.cut.links_eq
    omega
  have dis := (disjoint_verts_del H a.2).symm.mono_right
    ((h.chosen.1.1 _ hb).support.trans (verts_mono h.sub))
  have cover : ∀ x ∈ f ∩ verts K, ∃ c ∈ Q, c ≠ b ∧ score K c.1 c.2 = 1 ∧ x ∈ c.2 := by
    intro x hx
    have hi : (⟨f,x⟩ : Position α) ∈ incidences H K := mem_sigma.mpr ⟨hf,hx⟩
    rw [← h.paid] at hi
    obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hi
    have ne : c ≠ b := by
      rintro rfl
      rw [hD,mem_insert,mem_singleton] at hc'
      exact hc'.elim (fun eq => hfp (congrArg Sigma.fst eq)) (fun eq => hfq (congrArg Sigma.fst eq))
    exact ⟨c,hc,ne,(others c hc ne _ hc').2,(h.position hc hc').1⟩
  refine ⟨b,f,h,hb,sb,?_,dis,hf,out,heq,?_,cover⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hxk : x ∈ verts K := by
      rw [h.cut.verts_eq]
      exact mem_sdiff.mpr ⟨verts_mono h.valid.2.1 hx,hn⟩
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
    have hi : (⟨e,x⟩ : Position α) ∈ incidences H K :=
      mem_sigma.mpr ⟨hbase he,mem_inter.mpr ⟨hxe,hxk⟩⟩
    have hm : (⟨e,x⟩ : Position α) ∈ D b := by
      by_contra hm
      exact out ((show e = f from ht _ (mem_sdiff.mpr ⟨hi,hm⟩)) ▸ he)
    exact (h.position hb hm).1
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨c,hc,ne,_,hyc⟩ := cover y (mem_inter.mpr ⟨hy,(h.chosen.1.1 _ hb).support hy'⟩)
  exact disjoint_left.mp (h.chosen.1.2 hc hb ne) hyc hy'

theorem Valid.end_count (ha : Valid H H a) : (verts a.1 \ a.2).card = 2 := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := (show Valid H H a from ha)
  rw [ha.ends hE hI hg,card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_left))]
  decide

theorem MixedEnds.cost (m : MixedEnds H K a b f P Q D) :
    tau H = tau (del K b.2) + 6 := by
  have hn := m.h.st.ha.edges_nonempty
  have ha : tau H = tau K + 3 := by
    rw [m.h.cost]
    obtain ⟨_,hb,k,g,hg,hE,hI⟩ := m.h.valid
    have hs := m.h.pos
    rw [hE,hI] at hs
    change 0 < 2 - (contacts H k g).card at hs
    rw [hE] at hb
    rw [hI]
    exact Block.drop m.h.st.cr hn hg hb (by omega)
  have hb : tau K = tau (del K b.2) + 3 := by
    obtain ⟨_,hb,k,g,hg,hE,hI⟩ := m.h.chosen.1.1 _ m.hb
    have hs := m.full
    rw [hE,hI] at hs
    change 2 - (contacts K k g).card = 2 at hs
    rw [hE] at hb
    rw [hI]
    exact Block.drop m.h.cr (fun _ hi => hn _ (m.h.cut.strict.1 hi)) hg hb (by omega)
  omega

theorem MixedEnds.avoid (m : MixedEnds H K a b f P Q D) :
    ∃ x ∈ verts b.1 \ b.2, x ∉ f ∧
    (∀ T, IsTauSet (del K b.2) T → x ∈ T → Disjoint f T) ∧
    tau H ≤ tau (insert f (del (del K b.2) {x})) + 6 := by
  let G := del K b.2
  have vb := m.h.chosen.1.1 _ m.hb
  obtain ⟨u,v,_,he⟩ := card_eq_two.mp m.h.valid.end_count
  obtain ⟨x,hx,U,hU,hu,hv,hit⟩ := vb.pair
    (m.ends_inside (show u ∈ verts a.1 \ a.2 by rw [he];simp))
    (m.ends_inside (show v ∈ verts a.1 \ a.2 by rw [he];simp))
  have hsub : verts a.1 \ a.2 ⊆ U := by
    rw [he]
    exact insert_subset hu (singleton_subset_iff.mpr hv)
  have avoid : ∀ T, IsTauSet G T → x ∈ T → Disjoint f T := by
    intro T ht hxT
    by_contra hn
    obtain ⟨p,hp,hpT⟩ := not_disjoint_iff.mp hn
    have hh : IsTransversal K (U ∪ T) := by
      intro e hem
      by_cases hd : Disjoint e b.2
      · exact isTransversal_mono subset_union_right ht.1 _ (mem_filter.mpr ⟨hem,hd⟩)
      exact isTransversal_mono (insert_subset (mem_union_right _ hxT) subset_union_left)
        hit _ ((vb.intact_iff m.full hem).mpr hd)
    have tk : tau K = tau G + 3 := by
      obtain ⟨_,hb,k,g,hg,hE,hI⟩ := vb
      have hs := m.full
      rw [hE,hI] at hs
      change 2 - (contacts K k g).card = 2 at hs
      rw [hE] at hb
      unfold G
      rw [hI]
      exact Block.drop m.h.cr (m.h.st.ha.mono m.h.cut.strict.1).edges_nonempty hg hb (by omega)
    have ht' : IsTauSet K (U ∪ T) := by
      refine ⟨hh,le_antisymm ?_ (tau_le_card hh)⟩
      have := ht.2
      have := card_union_le U T
      omega
    apply not_all_links m.h.st m.h.cut.strict m.h.cut.co.1 ht'
    intro e hem
    obtain ⟨hem,z,hz⟩ := mem_filter.mp hem
    rw [m.split] at hem
    rcases mem_insert.mp hem with rfl|h
    · exact ⟨p,mem_inter.mpr ⟨hp,mem_union_right _ hpT⟩⟩
    obtain ⟨hz,hzv⟩ := mem_inter.mp hz
    rw [m.h.cut.verts_eq] at hzv
    exact ⟨z,mem_inter.mpr ⟨hz,mem_union_left _ (hsub
      (mem_sdiff.mpr ⟨mem_verts_of_mem h hz,(mem_sdiff.mp hzv).2⟩))⟩⟩
  have hxV : x ∈ verts K \ b.2 := mem_sdiff.mpr
    ⟨verts_mono vb.2.1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have st := m.h.st.restrict_step m.h.cut.strict m.h.cr m.h.cut.co m.h.chosen
  have hpos : Nonnegative unitCost K K := (nonnegative_iff st.hp).mpr (by
    change 0 ≤ gap K Q
    rw [m.h.eqK];decide)
  have hav : Available G x := by
    obtain ⟨_,hb,k,g,hg,hE,hI⟩ := vb
    have hs := m.full
    rw [hE,hI] at hs
    rw [hE] at hb
    rw [hI] at hxV
    change 2 - (contacts K k g).card = 2 at hs
    unfold G
    rw [hI]
    exact scored_exterior_available unitCost (fun _ _ => le_rfl) st.co st.ha.edges_nonempty
      st.cr (fun _ he => (st.ha.1.card3 _ he).le) st.ih hpos hg hb hb (by omega) _ hxV
  obtain ⟨T,hT,hxT⟩ := hav
  refine ⟨x,hx,disjoint_right.mp (avoid _ hT hxT) hxT,avoid,?_⟩
  let M := insert f (del G {x})
  have sub : M ⊆ H := insert_subset (mem_sdiff.mp m.extra).1
    ((del_subset _ _).trans ((del_subset _ _).trans m.h.cut.strict.1))
  obtain ⟨R,hR,_⟩ := exists_tauSet (m.h.st.ha.mono sub).edges_nonempty
  have hhit : IsTransversal G (insert x R) := by
    intro e he
    by_cases h : x ∈ e
    · exact ⟨x,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hR.1 e (mem_insert_of_mem
      (mem_filter.mpr ⟨he,disjoint_singleton_right.mpr h⟩))
  have hl : tau G ≤ tau M := by
    by_contra! hn
    have ht : IsTauSet G (insert x R) := by
      refine ⟨hhit,le_antisymm ?_ (tau_le_card hhit)⟩
      have := hR.2
      have := card_insert_le x R
      omega
    obtain ⟨p,hp⟩ := hR.1 f (mem_insert_self _ _)
    exact disjoint_left.mp (avoid _ ht (mem_insert_self _ _)) (mem_inter.mp hp).1
      (mem_insert_of_mem (mem_inter.mp hp).2)
  rw [m.cost]
  exact Nat.add_le_add_right hl _

end JSP621.Score
