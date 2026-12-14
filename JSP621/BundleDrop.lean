module
public import JSP621.HardTriple

/-! Simultaneous deletion of a scored subfamily. The interior
degree sum and the transferred score pay exactly eighteen units per
block. Four further units come from fully internal base edges. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a : Occ α} {P R : Finset (Occ α)}

theorem Valid.four_internal (ha : Valid H H a) :
    (a.1.filter (· ⊆ a.2)).card = 4 := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  have tab : ∀ k : Fin 3, ((base k).filter (· ⊆ interior)).card = 4 := by decide +kernel
  rw [hE,hI]
  have eq : (edges k g).filter (· ⊆ inside g) =
      ((base k).filter (· ⊆ interior)).image (Finset.image g) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,hsub⟩ := mem_filter.mp h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hf,?_⟩)
      intro i hi
      obtain ⟨j,hj,eq⟩ := mem_image.mp (hsub (mem_image_of_mem _ hi))
      exact hg (mem_union_right _ hj) (label_mem hf hi) eq ▸ hj
    intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hf).1,image_mono _ (mem_filter.mp hf).2⟩
  rw [eq,card_image_of_injOn ((labels_inj hg k).mono (coe_subset.mpr (filter_subset _ _))),tab]

theorem Step.bundle_estimate (h : Step H H P) (sub : R ⊆ P)
    (hk : K ⊂ H) (cr : Critical K) (gone : Disjoint (R.biUnion Prod.snd) (verts K)) :
    gap H P + 50 * R.card + 4 * ((verts H \ verts K) \ R.biUnion Prod.snd).card +
      (∑ x ∈ (verts H \ verts K) \ R.biUnion Prod.snd, deg H x : ℕ) +
      (comps K).card ≤ 18 * ((tau H : ℤ) - tau K) := by
  let V := R.biUnion Prod.snd
  let U := verts H \ verts K
  have val : ∀ a ∈ R, Valid H H a := fun a ha => h.hp.1.1 _ (sub ha)
  have ds : (R : Set (Occ α)).PairwiseDisjoint Prod.snd :=
    fun _ ha _ hb ne => h.hp.1.2 (sub ha) (sub hb) ne
  have vs : V ⊆ U := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(val _ ha).support hxa,disjoint_left.mp gone hx⟩
  have vc : V.card = R.card * 7 := by
    unfold V
    rw [card_biUnion ds,sum_congr rfl (show ∀ a ∈ R, a.2.card = 7 from
      fun _ ha => (val _ ha).seven),sum_const,smul_eq_mul]
  have points : R.card * 18 ≤ (∑ x ∈ V, deg H x) + amount H R := by
    unfold V amount total
    rw [sum_biUnion ds,← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ ha => (val _ ha).sixteen h.ha)
  let N := fun a : Occ α => a.1.filter (· ⊆ a.2)
  have nsub : R.biUnion N ⊆ (H \ K) \ links H K := by
    intro e he
    obtain ⟨a,ha,hE⟩ := mem_biUnion.mp he
    obtain ⟨he,hs⟩ := mem_filter.mp hE
    have em := (val _ ha).2.1 he
    have dd : Disjoint e (verts K) := gone.mono_left (hs.trans (fun _ hx =>
      mem_biUnion.mpr ⟨a,ha,hx⟩))
    obtain ⟨p,hp⟩ := h.ha.edges_nonempty _ em
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨em,fun hk => disjoint_left.mp dd hp
      (mem_verts_of_mem hk hp)⟩,fun h => ?_⟩
    exact not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h).2 dd
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  have nd : (R : Set (Occ α)).PairwiseDisjoint N := by
    intro a ha b hb ne
    exact ((val _ ha).disjoint_base (val _ hb) (ds ha hb ne) h3).mono
      (filter_subset _ _) (filter_subset _ _)
  have nbound := card_le_card nsub
  rw [card_biUnion nd,sum_congr rfl (show ∀ a ∈ R, (N a).card = 4 from
    fun _ ha => (val _ ha).four_internal),sum_const,smul_eq_mul] at nbound
  have links := card_sdiff_add_card_eq_card (show links H K ⊆ H \ K from filter_subset _ _)
  have kn := (h.ha.mono hk.1).edges_nonempty
  choose! Q hQ using fun C (hc : C ∈ comps K) =>
    h.pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hk)
      (cr.component kn hc) (component_connected kn hc)
  have est := aggregate unitCost h.co h.ha.edges_nonempty h.cr hk (fun C => amount H (Q C))
    (fun C hc => twin_piece unitCost (fun _ _ => le_rfl) h.co h.ha.edges_nonempty h.cr h3 h.ih
      (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hk)
      (cr.component kn hc) (component_connected kn hc) (hQ _ hc).1 (hQ _ hc).2)
  rw [← Nat.cast_sum] at est
  obtain ⟨hf,eq⟩ := join_families (Q := Q) hk.1 (fun _ hc => (hQ _ hc).1.1)
  let S := (comps K).biUnion Q
  have sep : ∀ a ∈ R, ∀ b ∈ S, Disjoint a.2 b.2 := by
    intro a ha b hb
    obtain ⟨C,hc,hm⟩ := mem_biUnion.mp hb
    exact gone.mono (fun _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩)
      (((hQ _ hc).1.1.1 _ hm).support.trans (verts_mono (isClosedIn_of_mem_comps hc).1))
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
  have := card_sdiff_add_card_eq_card vs
  have := sum_sdiff (f := deg H) vs
  have := card_sdiff_add_card_eq_card (verts_mono hk.1)
  have := card_sdiff_add_card_eq_card hk.1
  have := lost_budget h.ha hk.1
  unfold gap excess
  rw [ordinary_value] at est ⊢
  dsimp only [U,V,S] at *
  omega


theorem Step.bundle_lower (h : Step H H P) (sub : R ⊆ P) (pos : 0 ≤ gap H P) (le : R.card ≤ 4) :
    tau (del H (R.biUnion Prod.snd)) + 3 * R.card ≤ tau H := by
  rcases R.eq_empty_or_nonempty with rfl | ne
  · simp [del]
  let V := R.biUnion Prod.snd
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H V)).edges_nonempty
  have sv : V ⊆ verts H := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact (h.hp.1.1 _ (sub ha)).support hx
  have non : V.Nonempty := by
    obtain ⟨a,ha⟩ := ne
    obtain ⟨x,hx⟩ := (h.hp.1.1 _ (sub ha)).nonempty
    exact ⟨x,mem_biUnion.mpr ⟨a,ha,hx⟩⟩
  have := h.bundle_estimate sub (lt_of_le_of_lt hk (del_ssubset sv non)) ck
    ((disjoint_verts_del H V).symm.mono_right (verts_mono hk))
  rw [← tk]
  omega

theorem Valid.free_cover (ha : Valid H H a) (sa : 0 < score H a.1 a.2) :
    ∃ U : Finset α, U.card ≤ 3 ∧ ∀ e ∈ H, ¬ Disjoint e a.2 → (e ∩ U).Nonempty := by
  by_cases h : score H a.1 a.2 = 2
  · obtain ⟨x,hx⟩ := ha.nonempty
    obtain ⟨U,cu,_,tr⟩ := ha.ready h hx
    exact ⟨U,cu,tr⟩
  have ub : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  obtain ⟨f,u,d⟩ := ha.defect (by omega)
  obtain ⟨U,_,cu,hu,hit⟩ := d.complete
  refine ⟨U,cu,?_⟩
  intro e he hd
  by_cases hm : e ∈ a.1
  · exact hit e hm
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  rw [(d.unique (mem_sdiff.mpr ⟨he,hm⟩) hx hx').1]
  exact ⟨u,mem_inter.mpr ⟨d.hit,hu⟩⟩

theorem Step.bundle_drop (h : Step H H P) (sub : R ⊆ P) (pos : 0 ≤ gap H P) (le : R.card ≤ 4) :
    tau H = tau (del H (R.biUnion Prod.snd)) + 3 * R.card := by
  choose! U hU tr using fun a (ha : a ∈ R) =>
    (h.hp.1.1 _ (sub ha)).free_cover (h.hp.2.1 _ (sub ha))
  obtain ⟨S,hS,_⟩ := exists_tauSet
    (h.ha.mono (del_subset H (R.biUnion Prod.snd))).edges_nonempty
  have hit : IsTransversal H (S ∪ R.biUnion U) := by
    intro e he
    by_cases hd : Disjoint e (R.biUnion Prod.snd)
    · exact isTransversal_mono subset_union_left hS.1 _ (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hd
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp'
    obtain ⟨x,hx⟩ := tr a ha e he (not_disjoint_iff.mpr ⟨p,hp,hpa⟩)
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_right _
      (mem_biUnion.mpr ⟨a,ha,(mem_inter.mp hx).2⟩)⟩⟩
  apply le_antisymm _ (h.bundle_lower sub pos le)
  have hi := (tau_le_card hit).trans (card_union_le _ _)
  have hsum : (R.biUnion U).card ≤ ∑ _a ∈ R, 3 := card_biUnion_le.trans (sum_le_sum hU)
  rw [sum_const,smul_eq_mul] at hsum
  have := hS.2
  omega
end JSP621.Score
