module
public import JSP621.MixedEnds

/-! A raw deletion closes the intact case of §4.2. At the chosen
enabling end retain the redundant triple itself. The two entire bases
now have at most one residual position between them. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K L : System α} {a b : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)}
  {f : Finset α} {x : α}

theorem Step.bonus (h : Step H H P) (hs : K ⊂ H) (ck : Critical K)
    (ha : Valid H H a) (sa : score H a.1 a.2 = 2)
    (hk : K ⊆ del H a.2) :
    2 * value unitCost K + 2 + (comps K).card ≤
      (amount H P : ℤ) + (links H K).card + (incidences H K).card := by
  have hn := h.ha.edges_nonempty
  have kn := (h.ha.mono hs.1).edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  choose! R hR using fun C (hc : C ∈ comps K) =>
    h.pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hs)
      (ck.component kn hc) (component_connected kn hc)
  have agg := aggregate unitCost h.co hn h.cr hs (fun C => amount H (R C)) (fun C hc =>
    twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
      h3 h.ih (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hs)
      (ck.component kn hc) (component_connected kn hc) (hR _ hc).1 (hR _ hc).2)
  obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := ha
  rw [hE] at ho hb
  rw [hE,hI] at sa
  rw [hI] at hk
  change 2 - (contacts H k g).card = 2 at sa
  have ht := scored_transfer (Q := R) h.hp hg ho hb (by omega) hk (fun _ hc => (hR _ hc).1.1)
  omega

theorem small_positions (h3 : ∀ e ∈ H, e.card ≤ 3) {A : System α} (ha : A ⊆ H \ L)
    (hp : (positions A (verts L)).card ≤ 1) :
    (links H L).card + (incidences H L).card + 4 * A.card ≤ 4 * (H \ L).card + 2 := by
  let J := (H \ L) \ A
  have hj : J.card + A.card = (H \ L).card := card_sdiff_add_card_eq_card ha
  have he : (incidences H L).card =
      (positions J (verts L)).card + (positions A (verts L)).card := by
    unfold incidences positions J
    rw [card_sigma,card_sigma,card_sigma,sum_sdiff ha]
  have hpos : (positions J (verts L)).card ≤ J.card * 3 := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ verts L).card ≤ ∑ _e ∈ J, 3 := by
      apply sum_le_sum
      intro e hm
      exact (card_le_card inter_subset_left).trans (h3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1)
    simpa using h
  have hsub : links H L ⊆ J ∪ (positions A (verts L)).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    by_cases hm : e ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨hm,hx⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  have hl := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  omega

theorem MixedEnds.defective (m : MixedEnds H K a b f P Q D) :
    score H a.1 a.2 = 1 := by
  have sa := m.h.pos
  have smax : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  by_contra n
  have s : score H a.1 a.2 = 2 := by omega
  obtain ⟨x,hx,hxf,_,hcost⟩ := m.avoid
  let M := insert f (del (del K b.2) {x})
  have vb := m.h.chosen.1.1 _ m.hb
  have vB := vb.mono m.h.cut.strict.1
  have va := m.h.valid
  have hne := m.h.st.ha.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (m.h.st.ha.1.card3 _ he).le
  have hxk := verts_mono vb.2.1 (mem_sdiff.mp hx).1
  rw [m.h.cut.verts_eq] at hxk
  have nx : x ∉ a.2 ∪ b.2 :=
    fun h => (mem_union.mp h).elim (mem_sdiff.mp hxk).2 (mem_sdiff.mp hx).2
  let X := insert x (a.2 ∪ b.2)
  have sv : X ⊆ verts H :=
    insert_subset (mem_sdiff.mp hxk).1 (union_subset va.support vB.support)
  have sx : X.card = 15 := by
    unfold X
    rw [card_insert_of_notMem nx,card_union_of_disjoint m.separate,va.seven,vB.seven]
  have out : M ⊆ del H X := by
    intro e he
    rcases mem_insert.mp he with rfl|hm
    · have he := (mem_sdiff.mp m.extra).1
      have hd : Disjoint e a.2 := not_not.mp (mt (va.intact_iff s he).mpr m.outside)
      exact mem_filter.mpr ⟨he,disjoint_insert_right.mpr
        ⟨hxf,disjoint_union_right.mpr ⟨hd,m.avoids⟩⟩⟩
    obtain ⟨he,hd⟩ := mem_filter.mp hm
    obtain ⟨he,hb⟩ := mem_filter.mp he
    obtain ⟨he,ha⟩ := mem_filter.mp (m.h.sub he)
    exact mem_filter.mpr ⟨he,disjoint_insert_right.mpr
      ⟨disjoint_singleton_right.mp hd,disjoint_union_right.mpr ⟨ha,hb⟩⟩⟩
  obtain ⟨L,hl,ht,cl⟩ := reduce_critical (m.h.st.ha.mono (out.trans (del_subset _ _))).edges_nonempty
  have hsub := hl.trans out
  have sl : L ⊂ H := lt_of_le_of_lt hsub (del_ssubset sv (insert_nonempty _ _))
  have hv : (verts L).card + 15 ≤ (verts H).card := by
    have := card_verts_eq_del sv
    have := card_le_card (verts_mono hsub)
    omega
  have hV : Disjoint (verts L) X := (disjoint_verts_del H X).mono_left (verts_mono hsub)
  obtain ⟨hnx,hd⟩ := disjoint_insert_right.mp hV
  obtain ⟨hda,hdb⟩ := disjoint_union_right.mp hd
  have hla : L ⊆ del H a.2 := fun _ he => mem_filter.mpr ⟨sl.1 he,
    disjoint_left.mpr fun _ hh => disjoint_left.mp hda (mem_verts_of_mem he hh)⟩
  have d := va.disjoint_base vB m.separate h3
  have sub : a.1 ∪ b.1 ⊆ H \ L := by
    intro e he
    rcases mem_union.mp he with hm|hm
    · refine mem_sdiff.mpr ⟨va.2.1 hm,fun hn => ?_⟩
      have := va.two_inside hm
      rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp (hla hn)).2,card_empty] at this
      omega
    refine mem_sdiff.mpr ⟨vB.2.1 hm,fun hn => ?_⟩
    have hdb' : Disjoint e b.2 := disjoint_left.mpr fun _ hh =>
      disjoint_left.mp hdb (mem_verts_of_mem hn hh)
    have := vB.two_inside hm
    rw [disjoint_iff_inter_eq_empty.mp hdb',card_empty] at this
    omega
  have hsmall : (positions (a.1 ∪ b.1) (verts L)).card ≤ 1 := by
    have hpos := vb.away_erase hx hdb
    rw [erase_eq_of_notMem hnx] at hpos
    apply le_trans (card_le_card ?_) hpos
    intro p hp
    obtain ⟨he,hz⟩ := mem_sigma.mp hp
    rcases mem_union.mp he with ha|hb
    · obtain ⟨hz,hzv⟩ := mem_inter.mp hz
      exact (disjoint_left.mp hdb hzv (m.ends_inside (mem_sdiff.mpr
        ⟨mem_verts_of_mem ha hz,disjoint_left.mp hda hzv⟩))).elim
    exact mem_sigma.mpr ⟨hb,hz⟩
  have hp := small_positions h3 sub hsmall
  rw [card_union_of_disjoint d,va.six,vB.six] at hp
  have hbonus := m.h.st.bonus sl cl va s hla
  have eq := m.h.eq
  unfold gap excess at eq
  rw [ordinary_value] at eq hbonus
  have := card_sdiff_add_card_eq_card sl.1
  have hc : tau H ≤ tau L + 6 := by rw [ht]; exact hcost
  omega

end JSP621.Score
