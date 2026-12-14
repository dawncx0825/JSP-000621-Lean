module
public import JSP621.BundleDrop

/-! Accounting with any number of the original contacts retained as
leaves. A retained contact never enters the restored packing. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K C : System α} {P R : Finset (Occ α)}
  {V : Finset α}

def extPos (H K : System α) (V : Finset α) (C : System α) :=
  positions (H \ K) (verts C \ V)

theorem extPos_bound (H K : System α) (V : Finset α) :
    (∑ C ∈ comps K, (extPos H K V C).card) ≤ (positions (H \ K) (verts K \ V)).card := by
  have ds : (comps K : Set (System α)).PairwiseDisjoint (extPos H K V) :=
    disjoint_positions (H \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C \ V) from fun _ ha _ hb ne =>
        (disjoint_verts_of_comps ha hb ne).mono sdiff_subset sdiff_subset)
  rw [← card_biUnion ds]
  apply card_le_card
  intro p hp
  obtain ⟨C,hc,hm⟩ := mem_biUnion.mp hp
  obtain ⟨he,hz⟩ := mem_sigma.mp hm
  obtain ⟨hz,hv⟩ := mem_inter.mp hz
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  exact mem_sigma.mpr ⟨he,mem_inter.mpr ⟨hz,mem_sdiff.mpr
    ⟨verts_mono (isClosedIn_of_mem_comps hc).1 hv,hn⟩⟩⟩

theorem extPos_sum (ha : InA H) (hs : K ⊆ H) (vs : V ⊆ verts H)
    (low : ∀ z ∈ V, deg K z ≤ 1) :
    (positions (H \ K) (verts K \ V)).card + (∑ z ∈ V, deg H z) ≤
      3 * (H \ K).card + (V ∩ verts K).card := by
  have add := positions_add hs (empty_subset _) V
  rw [sdiff_empty,sdiff_empty,incidence_degree,incidence_degree,incidence_degree] at add
  have de : (∑ z ∈ V, deg K z) ≤ (V ∩ verts K).card := by
    have b : (∑ z ∈ V ∩ verts K, deg K z) ≤ ∑ _z ∈ V ∩ verts K, 1 :=
      sum_le_sum fun z hz => low z (mem_inter.mp hz).1
    rw [sum_const,smul_eq_mul,mul_one] at b
    refine le_trans (le_of_eq ?_) b
    symm
    apply sum_subset inter_subset_left
    intro z hz no
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun e he =>
      no (mem_inter.mpr ⟨hz,mem_verts_of_mem (mem_filter.mp he).1 (mem_filter.mp he).2⟩)
  have b := sum_le_sum_of_subset (f := deg (H \ K))
    (union_subset ((show verts K \ V ⊆ verts K from sdiff_subset).trans (verts_mono hs)) vs)
  rw [sum_union sdiff_disjoint,sum_deg_over (verts_mono (show H \ K ⊆ H from sdiff_subset)),
    ← sum_deg_card,sum_deg_eq (ha.mono sdiff_subset).1] at b
  rw [incidence_degree]
  omega

theorem leaf_avoids {a : Occ α} (low : ∀ z ∈ V, deg K z ≤ 1)
    (hs : C ⊆ K) (h : Valid H C a) : Disjoint V a.2 := by
  apply disjoint_left.mpr
  intro z hz hz'
  have := (h.degree hz').trans (E757.deg_mono hs _)
  exact (by have := low z hz; omega)

theorem Step.leaf_piece (h : Step H H P) (hk : K ⊂ H) (cr : Critical K)
    (low : ∀ z ∈ V, deg K z ≤ 1) (hc : C ∈ comps K) :
    ∃ Q c, Family H C Q ∧ (Disjoint (verts C) V → Slots H C c) ∧
      (¬Disjoint (verts C) V → c = 2) ∧
      2 * value unitCost C + (if Disjoint (verts C) V then 1 else 0) ≤
        (amount H Q : ℤ) + c + (extPos H K V C).card := by
  have hs := (isClosedIn_of_mem_comps hc).1
  have s := lt_of_le_of_lt hs hk
  have kn := (h.ha.mono hk.1).edges_nonempty
  have co := component_connected kn hc
  have cc := cr.component kn hc
  obtain ⟨Q,hq,pairs⟩ := h.pairs C s cc co
  by_cases dis : Disjoint (verts C) V
  · obtain ⟨c,cap,le⟩ := twin_piece unitCost (fun _ _ => le_rfl) h.co h.ha.edges_nonempty h.cr
      (fun e he => (h.ha.1.card3 _ he).le) h.ih s cc co hq pairs
    refine ⟨Q,c,hq.1,fun _ => cap,fun no => (no dis).elim,?_⟩
    rw [ite_eq_left dis,extPos,sdiff_eq_self_of_disjoint dis]
    unfold incidences at le
    have := card_le_card (component_positions (H := H) hc)
    omega
  have ne : ¬ Compatible C := by
    obtain ⟨z,hz,hv⟩ := not_disjoint_iff.mp dis
    obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
    exact leaf_not_compatible he hze (h.ha.1.card3 _ (s.1 he))
      fun d hd hzd => card_le_one.mp (low z hv) _ (mem_filter.mpr ⟨hs hd,hzd⟩)
        _ (mem_filter.mpr ⟨hs he,hze⟩)
  have he := (h.ih C s cc co Q hq).1.resolve_right fun e => ne e.2.2
  obtain ⟨D,hdis,hD⟩ := charges (F := Prod.fst) s.1
    (fun d hd => (hq.1.1 d hd).2.1) hq.1.2
  have eq : amount H Q + (Q.biUnion D).card = amount C Q := by
    unfold amount total
    rw [card_biUnion hdis,← sum_add_distrib]
    exact sum_congr rfl fun d hd => (hD d hd).2
  have sub : Q.biUnion D ⊆ extPos H K V C := by
    intro i hi
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
    have hv := hq.1.1 d hd
    have hm := (hD d hd).1 hi
    have hx := (mem_inter.mp (mem_sigma.mp hm).2).2
    have hp : i ∈ incidences H C := positions_subset _ hv.support hm
    exact mem_sigma.mpr ⟨(mem_sigma.mp (component_positions hc hp)).1,
      mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,mem_sdiff.mpr ⟨point_mem hp,
        disjoint_right.mp (leaf_avoids low hs hv) hx⟩⟩⟩
  refine ⟨Q,2,hq.1,fun d => (dis d).elim,fun _ => rfl,?_⟩
  rw [ite_eq_right dis]
  have := card_le_card sub
  unfold excess at he
  omega


theorem Step.leaf_cap (h : Step H H P) (hk : K ⊂ H)
    (c : System α → ℕ)
    (cap : ∀ C ∈ comps K, Disjoint (verts C) V → Slots H C (c C))
    (sp : ∀ C ∈ comps K, ¬Disjoint (verts C) V → c C = 2)
    {N : System α} (hs : N ⊆ H \ K) (only : ∀ e ∈ N, e ⊆ V)
    (lt : N.card < (H \ K).card) :
    (∑ C ∈ comps K, c C) + N.card < (H \ K).card + 2 * (V ∩ verts K).card := by
  let B := (comps K).filter fun C => Disjoint (verts C) V
  let S := comps K \ B
  have bs : B ⊆ comps K := filter_subset _ _
  have ss : S ⊆ comps K := sdiff_subset
  have off : ∀ C ∈ S, ¬Disjoint (verts C) V :=
    fun C hc hd => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨ss hc,hd⟩)
  have lim : S.card ≤ (V ∩ verts K).card := by
    obtain ⟨e,he⟩ := h.co.1
    have : Nonempty α := (h.ha.edges_nonempty _ he).to_subtype.map Subtype.val
    choose! f pf using fun C hc => not_disjoint_iff.mp (off C hc)
    apply card_le_card_of_injOn f
    · intro C hc
      exact mem_inter.mpr ⟨(pf _ hc).2,
        verts_mono (isClosedIn_of_mem_comps (ss hc)).1 (pf _ hc).1⟩
    intro A ha B hb eq
    by_contra ne
    exact disjoint_left.mp (disjoint_verts_of_comps (ss ha) (ss hb) ne)
      (pf _ ha).1 (eq.symm ▸ (pf _ hb).1)
  have bound : (∑ C ∈ B, c C) + N.card < (H \ K).card := by
    rcases B.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,zero_add]; exact lt
    have b := strict_matching h.co h.ha.edges_nonempty h.cr B c he
      (fun C hC => ⟨nonempty_of_mem_comps (bs hC),lt_of_le_of_lt
        (isClosedIn_of_mem_comps (bs hC)).1 hk⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps (bs hu) (bs hv) hn)
      (fun _ hC => (cap _ (bs hC) (mem_filter.mp hC).2).capacity)
    have sub : B.biUnion (links H) ⊆ (H \ K) \ N := by
      intro e he
      refine mem_sdiff.mpr ⟨surviving_links H K
        (biUnion_subset_biUnion_of_subset_left _ bs he),?_⟩
      intro hn
      obtain ⟨C,hc,h⟩ := mem_biUnion.mp he
      obtain ⟨_,z,hz⟩ := mem_filter.mp h
      exact disjoint_left.mp (mem_filter.mp hc).2 (mem_inter.mp hz).2
        (only e hn (mem_inter.mp hz).1)
    exact (Nat.add_lt_add_right (b.trans_le (card_le_card sub)) N.card).trans_eq
      (card_sdiff_add_card_eq_card hs)
  have eq : S.card * 2 + (∑ C ∈ B, c C) = ∑ C ∈ comps K, c C := by
    have es : (∑ C ∈ S, c C) = S.card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ S, c C = 2 from
        fun C hc => sp C (ss hc) (off C hc)),sum_const,smul_eq_mul]
    rw [← es]
    exact sum_sdiff bs
  omega

set_option maxHeartbeats 600000 in
theorem Step.bundle_leaf (h : Step H H P) (sub : R ⊆ P) (ne : R.Nonempty)
    (hk : K ⊂ H) (cr : Critical K) (low : ∀ z ∈ R.biUnion Prod.snd, deg K z ≤ 1)
    (gone : Disjoint (R.biUnion Prod.fst) K) :
    gap H P + 50 * R.card < 18 * ((tau H : ℤ) - tau K) +
      7 * (R.biUnion Prod.snd ∩ verts K).card := by
  let V := R.biUnion Prod.snd
  have val : ∀ a ∈ R, Valid H H a := fun a ha => h.hp.1.1 _ (sub ha)
  have ds : (R : Set (Occ α)).PairwiseDisjoint Prod.snd :=
    fun _ ha _ hb ne => h.hp.1.2 (sub ha) (sub hb) ne
  have vs : V ⊆ verts H := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact (val _ ha).support hx
  have vc : V.card = R.card * 7 := by
    unfold V
    rw [card_biUnion ds,sum_congr rfl (show ∀ a ∈ R, a.2.card = 7 from
      fun _ ha => (val _ ha).seven),sum_const,smul_eq_mul]
  have points : R.card * 18 ≤ (∑ x ∈ V, deg H x) + amount H R := by
    unfold V amount total
    rw [sum_biUnion ds,← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ ha => (val _ ha).sixteen h.ha)
  let N := fun a : Occ α => a.1.filter (· ⊆ a.2)
  have nsub : R.biUnion N ⊆ H \ K := by
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    have em := (mem_filter.mp he).1
    exact mem_sdiff.mpr ⟨(val _ ha).2.1 em,disjoint_left.mp gone (mem_biUnion.mpr ⟨a,ha,em⟩)⟩
  have only : ∀ e ∈ R.biUnion N, e ⊆ V := by
    intro e he z hz
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨a,ha,(mem_filter.mp he).2 hz⟩
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  have nd : (R : Set (Occ α)).PairwiseDisjoint N := by
    intro a ha b hb ne
    exact ((val _ ha).disjoint_base (val _ hb) (ds ha hb ne) h3).mono
      (filter_subset _ _) (filter_subset _ _)
  have nd' : (R : Set (Occ α)).PairwiseDisjoint Prod.fst :=
    fun _ ha _ hb ne => (val _ ha).disjoint_base (val _ hb) (ds ha hb ne) h3
  have six := card_le_card (show R.biUnion Prod.fst ⊆ H \ K from by
    intro e he
    refine mem_sdiff.mpr ⟨?_,disjoint_left.mp gone he⟩
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact (val _ ha).2.1 he)
  rw [card_biUnion nd',sum_congr rfl (show ∀ a ∈ R, a.1.card = 6 from
    fun _ ha => (val _ ha).six),sum_const,smul_eq_mul] at six
  have four : (R.biUnion N).card = R.card * 4 := by
    rw [card_biUnion nd,sum_congr rfl (show ∀ a ∈ R, (N a).card = 4 from
      fun _ ha => (val _ ha).four_internal),sum_const,smul_eq_mul]
  have kn := (h.ha.mono hk.1).edges_nonempty
  choose! Q c hQ using fun C hc => h.leaf_piece hk cr low (C := C) hc
  have cap := h.leaf_cap hk c (fun C hc => (hQ C hc).2.1)
    (fun C hc => (hQ C hc).2.2.1) nsub only (by have := ne.card_pos; omega)
  have est := sum_le_sum (s := comps K) (fun C hc =>
    show 2 * value unitCost C ≤ (amount H (Q C) : ℤ) + c C + (extPos H K V C).card from by
      have t := (hQ C hc).2.2.2
      dsimp only [V]
      split at t <;> omega)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at est
  obtain ⟨hf,eq⟩ := join_families (Q := Q) hk.1 (fun _ hc => (hQ _ hc).1)
  let S := (comps K).biUnion Q
  have sep : ∀ a ∈ R, ∀ b ∈ S, Disjoint a.2 b.2 := by
    intro a ha b hb
    obtain ⟨C,hc,hm⟩ := mem_biUnion.mp hb
    exact (leaf_avoids low (isClosedIn_of_mem_comps hc).1 ((hQ _ hc).1.1 _ hm)).mono_left
      (fun _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩)
  have dis : Disjoint R S := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx⟩ := (val _ ha).nonempty
    exact disjoint_left.mp (sep a ha a hb) hx hx
  have both : Family H H (R ∪ S) := by
    refine ⟨fun a ha => (mem_union.mp ha).elim (val a) (hf.1 a),?_⟩
    intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact ds ha hb ne
    · exact sep a ha b hb
    · exact (sep b hb a ha).symm
    exact hf.2 ha hb ne
  have add : amount H (R ∪ S) = amount H R + amount H S := sum_union dis
  have before := h.hp.2.2 _ both
  rw [add,eq] at before
  have hu := card_le_card (union_subset vs (verts_mono hk.1))
  have := card_union_add_card_inter V (verts K)
  have := card_sdiff_add_card_eq_card hk.1
  have := extPos_bound H K V
  have := extPos_sum h.ha hk.1 vs low
  unfold gap excess
  rw [ordinary_value] at est ⊢
  dsimp only [V,S] at *
  omega
end JSP621.Score
