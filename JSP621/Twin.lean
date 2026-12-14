module
public import JSP621.ScoredFailure
public import JSP621.LowContact

/-! Simultaneous removal of two disjoint intact blocks, Liu §3.1.
An extra lost point costs its full degree in addition to four units.
Only the weak numerical induction hypothesis on strict subfamilies is used. -/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {a b : Occ α}

theorem Valid.two_inside (ha : Valid O H a) {e : Finset α} (he : e ∈ a.1) :
    2 ≤ (e ∩ a.2).card := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  rw [hE] at he
  rw [hI]
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  have hinj : Set.InjOn g ↑(f ∩ interior) :=
    hg.mono (coe_subset.mpr (inter_subset_right.trans subset_union_right))
  have h := ((incidence k).2.2.1 f hf).2
  rw [← card_image_of_injOn hinj] at h
  exact h.trans (card_le_card (image_inter_subset _ _ _))

theorem Valid.disjoint_base (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (h3 : ∀ e ∈ H, e.card ≤ 3) : Disjoint a.1 b.1 := by
  apply disjoint_left.mpr
  intro e he hf
  have hd' : Disjoint (e ∩ a.2) (e ∩ b.2) := hd.mono inter_subset_right inter_subset_right
  have hs : (e ∩ a.2) ∪ (e ∩ b.2) ⊆ e := union_subset inter_subset_left inter_subset_left
  have := (card_le_card hs).trans (h3 e (ha.2.1 he))
  rw [card_union_of_disjoint hd'] at this
  have := ha.two_inside he
  have := hb.two_inside hf
  omega

theorem Valid.seven (ha : Valid O H a) : a.2.card = 7 := by
  obtain ⟨_,_,_,g,hg,_,hI⟩ := ha
  rw [hI]
  unfold inside
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
  decide

theorem Valid.six (ha : Valid O H a) : a.1.card = 6 := by
  obtain ⟨_,_,k,g,hg,hE,_⟩ := ha
  rw [hE]
  unfold edges
  rw [card_image_of_injOn (labels_inj hg k)]
  exact (incidence k).1

theorem Valid.away (ha : Valid O H a) {W : Finset α} (hd : Disjoint W a.2) :
    (positions a.1 W).card ≤ 2 := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  rw [hI] at hd
  rw [hE]
  unfold positions edges
  rw [card_sigma,sum_image (labels_inj hg k),← (edge_table k).2]
  apply sum_le_sum
  intro e _
  refine le_trans (card_le_card ?_) (card_image_le (f := g) (s := e \ interior))
  intro x hx
  obtain ⟨hme,hx⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hme
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun h =>
    disjoint_left.mp hd hx (mem_image_of_mem _ h)⟩)

theorem Valid.intact_iff (ha : Valid O H a) (hs : score H a.1 a.2 = 2)
    {e : Finset α} (he : e ∈ H) : e ∈ a.1 ↔ ¬ Disjoint e a.2 := by
  constructor
  · intro hm hd
    have := ha.two_inside hm
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at this
    omega
  intro hd
  by_contra h
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  have hp : (⟨e,x⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
    mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,h⟩,mem_inter.mpr ⟨hx,hx'⟩⟩
  have := card_pos.mpr ⟨_,hp⟩
  unfold score at hs
  omega

theorem twin_budget (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (h3 : ∀ e ∈ H, e.card ≤ 3) {X : Finset α} (hx : Disjoint X (a.2 ∪ b.2))
    (hk : K ⊆ del H (X ∪ (a.2 ∪ b.2))) :
    12 ≤ (H \ K).card ∧ (links H K).card + 8 ≤ (H \ K).card ∧
    (incidences H K).card + (positions H X).card + 32 ≤ 3 * (H \ K).card := by
  let A := a.1 ∪ b.1
  let J := (H \ K) \ A
  let W := verts K ∪ X
  have hkv := (disjoint_verts_del H _).mono_left (verts_mono hk)
  have hdw : Disjoint W (a.2 ∪ b.2) :=
    disjoint_union_left.mpr ⟨hkv.mono_right subset_union_right,hx⟩
  have hbase : ∀ c : Occ α, Valid O H c → c.2 ⊆ a.2 ∪ b.2 → c.1 ⊆ H \ K := by
    intro c hc hs e he
    refine mem_sdiff.mpr ⟨hc.2.1 he,fun hm => ?_⟩
    have h : Disjoint e c.2 := (mem_filter.mp (hk hm)).2.mono_right
      (hs.trans subset_union_right)
    have := hc.two_inside he
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at this
    omega
  have hs : A ⊆ H \ K :=
    union_subset (hbase _ ha subset_union_left) (hbase _ hb subset_union_right)
  have he : A.card = 12 := by
    unfold A
    rw [card_union_of_disjoint (ha.disjoint_base hb hd h3),ha.six,hb.six]
  have hj : J.card + A.card = (H \ K).card := card_sdiff_add_card_eq_card hs
  have hp : (positions A W).card ≤ 4 := by
    have ha' := ha.away (hdw.mono_right subset_union_left)
    have hb' := hb.away (hdw.mono_right subset_union_right)
    unfold positions at *
    rw [card_sigma] at ha' hb' ⊢
    unfold A
    rw [sum_union (ha.disjoint_base hb hd h3)]
    omega
  have hsub : links H K ⊆ J ∪ (positions A W).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    by_cases hm : e ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr
        ⟨hm,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  have hl := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  have hc : (positions (H \ K) W).card = (positions J W).card + (positions A W).card := by
    unfold positions J
    rw [card_sigma,card_sigma,card_sigma,sum_sdiff hs]
  have hpos : (positions J W).card ≤ J.card * 3 := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ W).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e hm => (card_le_card inter_subset_left).trans
        (h3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1)
    simpa using h
  have hdis : Disjoint (incidences H K) (positions H X) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact disjoint_left.mp hkv (point_mem h₁)
      (mem_union_left _ (mem_inter.mp (mem_sigma.mp h₂).2).2)
  have hu : incidences H K ∪ positions H X ⊆ positions (H \ K) W := by
    intro p hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨he,hx⟩ := mem_sigma.mp h
      exact mem_sigma.mpr ⟨he,mem_inter.mpr
        ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩⟩
    obtain ⟨he,hx⟩ := mem_sigma.mp h
    obtain ⟨hxe,hxX⟩ := mem_inter.mp hx
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,fun hm =>
      disjoint_left.mp (mem_filter.mp (hk hm)).2 hxe (mem_union_left _ hxX)⟩,
      mem_inter.mpr ⟨hxe,mem_union_right _ hxX⟩⟩
  have := card_le_card hu
  rw [card_union_of_disjoint hdis] at this
  omega

theorem Valid.add_intact (ha : Valid O H a) (hs : score H a.1 a.2 = 2)
    {P : Finset (Occ α)} (hf : Family O H P) (hd : ∀ b ∈ P, Disjoint a.2 b.2) :
    Family O H (insert a P) ∧ amount H (insert a P) = 2 + amount H P := by
  have h : a ∉ P := by
    intro hm
    obtain ⟨x,hx⟩ := ha.nonempty
    exact disjoint_left.mp (hd a hm) hx hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|h'
    · exact ha
    exact hf.1 _ h'
  · intro b hb c hc hne
    rcases mem_insert.mp hb with rfl | h'
    · rcases mem_insert.mp hc with rfl | h''
      · exact (hne rfl).elim
      exact hd c h''
    rcases mem_insert.mp hc with rfl | h''
    · exact (hd b h').symm
    exact hf.2 h' h'' hne
  unfold amount total
  rw [sum_insert h,hs]

theorem twin_transfer (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    {X : Finset α} (hk : K ⊆ del H (X ∪ (a.2 ∪ b.2)))
    {Q : System α → Finset (Occ α)} (hq : ∀ C ∈ comps K, Family O C (Q C)) :
    (∑ C ∈ comps K, (amount H (Q C) : ℤ)) + 4 ≤ (amount H P : ℤ) := by
  obtain ⟨hf,he⟩ := join_families (hk.trans (del_subset _ _)) hq
  have hdis : ∀ c ∈ (comps K).biUnion Q, Disjoint (a.2 ∪ b.2) c.2 := by
    intro c hc
    obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hc
    exact (disjoint_verts_del H _).symm.mono subset_union_right
      (((hq _ hC).1 _ hm).support.trans (verts_mono ((isClosedIn_of_mem_comps hC).1.trans hk)))
  obtain ⟨hf',he'⟩ := hb.add_intact sb hf
    (fun _ h => (hdis _ h).mono_left subset_union_right)
  have hdis' : ∀ c ∈ insert b ((comps K).biUnion Q), Disjoint a.2 c.2 := by
    intro c hc
    rcases mem_insert.mp hc with rfl | h
    · exact hd
    exact (hdis _ h).mono_left subset_union_left
  obtain ⟨hf'',he''⟩ := ha.add_intact sa hf' hdis'
  have := hp.2.2 _ hf''
  rw [he'',he',he] at this
  rw [← Nat.cast_sum]
  omega

/-- Pay for both blocks and for any further lost vertices with all
their incidences, whether on an end edge or on another edge. -/
theorem twin_estimate (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {X : Finset α} (hx : Disjoint X (a.2 ∪ b.2)) (hxv : X ⊆ verts H)
    (hk : K ⊆ del H (X ∪ (a.2 ∪ b.2))) (hcrit : Critical K) :
    excess (value w H) (amount H P) + 100 + 4 * (X.card : ℤ) + (positions H X).card <
      18 * ((tau H : ℤ) - tau K) := by
  classical
  obtain ⟨hm,hl,hi⟩ := twin_budget ha hb hd h3 hx hk
  have hs := hk.trans (del_subset _ _)
  have hsub : K ⊂ H := by
    refine ⟨hs,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hm
    omega
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne e (hsub.1 he)
  choose Q hQ using fun C : System α => exists_maximizing O C
  let r := fun C => amount H (Q C)
  have hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2*value w C ≤ (r C : ℤ) + c + (incidences H C).card := by
    intro C hC
    have s : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hkn hC
    have hconn := component_connected hkn hC
    have hpair : Nonnegative w O C → IntactPairs C (Q C) Prod.fst Prod.snd := fun hnn =>
      weak_intact w (fun e he => hw _ (s.1 he)) hconn (fun e he => hne _ (s.1 he)) hcc
        (fun e he => h3 _ (s.1 he)) hnn (fun D hd => ih D (lt_trans hd s)) (Q C) (hQ C).1
    obtain ⟨c,hs,h⟩ := weak_piece w hc hne crit s hconn.1 hcc
      (ih C s hcc hconn) (hQ C) hpair (b := 0) (by decide) (by simp)
    exact ⟨c,hs,by simpa [r] using h⟩
  have hsum : 2 * value w K + 9 ≤ (∑ C ∈ comps K, (r C : ℤ)) +
      (H \ K).card + (incidences H K).card := by
    rcases K.eq_empty_or_nonempty with he | he
    · subst K
      have hz : value w ∅ = 0 := by simp [value,tau_empty,verts]
      have hpos : 0 ≤ ∑ C ∈ comps (∅ : System α), (r C : ℤ) := by positivity
      omega
    have := weak_aggregate w hc hne crit hsub he r hloc
    omega
  have ht : (∑ C ∈ comps K, (r C : ℤ)) + 4 ≤ (amount H P : ℤ) :=
    twin_transfer ha hb hd sa sb hp hk (Q := Q) (fun C _ => (hQ C).1)
  have hcard := card_verts_eq_del (union_subset hxv (union_subset ha.support hb.support))
  rw [card_union_of_disjoint hx,card_union_of_disjoint hd,ha.seven,hb.seven] at hcard
  have hv := card_le_card (verts_mono hk)
  have h : ∑ _e ∈ H \ K, (2 : ℤ) ≤ ∑ e ∈ H \ K, (w e : ℤ) :=
    sum_le_sum fun e he => by exact_mod_cast hw e (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at h
  have := sum_sdiff (f := fun e => (w e : ℤ)) hs
  unfold excess
  unfold value at hsum ⊢
  omega

theorem twin_lower (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 0 ≤ excess (value w H) (amount H P))
    (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2) :
    tau (del H (a.2 ∪ b.2)) + 6 ≤ tau H := by
  obtain ⟨K,hk,ht,hcrit⟩ := reduce_critical (H := del H (∅ ∪ (a.2 ∪ b.2)))
    (fun e h => hne _ ((del_subset _ _) h))
  have := twin_estimate w hw hc hne crit h3 ih hp ha hb hd sa sb
    (X := ∅) (by simp) (empty_subset _) hk hcrit
  rw [empty_union] at ht
  omega

theorem twin_complete (ha : Valid O H a) (hb : Valid O H b)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    (ht : tau (del H (a.2 ∪ b.2)) + 6 ≤ tau H)
    {T U V : Finset α} (hT : IsTauSet (del H (a.2 ∪ b.2)) T)
    (hU : U.card ≤ 3) (hV : V.card ≤ 3)
    (hu : IsTransversal a.1 (U ∪ T)) (hv : IsTransversal b.1 V) :
    IsTauSet H ((U ∪ T) ∪ V) := by
  have htr : IsTransversal H ((U ∪ T) ∪ V) := by
    intro e he
    by_cases h : e ∈ a.1
    · exact isTransversal_mono subset_union_left hu _ h
    by_cases h' : e ∈ b.1
    · exact isTransversal_mono subset_union_right hv _ h'
    have hd1 := not_not.mp (mt (ha.intact_iff sa he).mpr h)
    have hd2 := not_not.mp (mt (hb.intact_iff sb he).mpr h')
    exact isTransversal_mono (subset_union_right.trans subset_union_left) hT.1 _
      (mem_filter.mpr ⟨he,disjoint_union_right.mpr ⟨hd1,hd2⟩⟩)
  refine ⟨htr,le_antisymm ?_ (tau_le_card htr)⟩
  have := card_union_le U T
  have := card_union_le (U ∪ T) V
  have := hT.2
  omega

theorem Valid.single (ha : Valid O H a) {x : α} (hx : x ∈ a.2) :
    ∃ T : Finset α, T.card ≤ 3 ∧ x ∈ T ∧ IsTransversal a.1 T := by
  obtain ⟨_,_,k,g,_,hE,hI⟩ := ha
  rw [hI] at hx
  rw [hE]
  obtain ⟨T,_,hT,hxT,ht⟩ := prescribe k g hx
  exact ⟨T,hT,hxT,ht⟩

theorem twin_drop (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 0 ≤ excess (value w H) (amount H P))
    (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2) :
    tau H = tau (del H (a.2 ∪ b.2)) + 6 := by
  have hl := twin_lower w hw hc hne crit h3 ih hp he ha hb hd sa sb
  obtain ⟨x,hx⟩ := ha.nonempty
  obtain ⟨y,hy⟩ := hb.nonempty
  obtain ⟨U,hU,_,hu⟩ := ha.single hx
  obtain ⟨V,hV,_,hv⟩ := hb.single hy
  obtain ⟨T,hT,_⟩ := exists_tauSet (E := del H (a.2 ∪ b.2))
    (fun e hm => hne _ ((del_subset _ _) hm))
  have := (twin_complete ha hb sa sb hl hT hU hV
    (isTransversal_mono subset_union_left hu) hv).2
  have := card_union_le U T
  have := card_union_le (U ∪ T) V
  have := hT.2
  omega

theorem twin_available (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 0 ≤ excess (value w H) (amount H P))
    (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {x : α} (hx : x ∈ verts H \ (a.2 ∪ b.2))
    (hdx : 4 ≤ excess (value w H) (amount H P) + deg H x) :
    Available (del H (a.2 ∪ b.2)) x := by
  by_contra hbad
  let R := del H (a.2 ∪ b.2)
  have hn : ∀ e ∈ R, e.Nonempty := fun e he => hne e ((del_subset H _) he)
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hbad ⟨T,hT,hm⟩)
  obtain ⟨K,hk,heq,hcrit⟩ := reduce_critical (H := del R {x})
    (fun e he => hn _ ((del_subset R _) he))
  have hd' : del R {x} = del H ({x} ∪ (a.2 ∪ b.2)) := by
    ext e
    simp [R,del,and_comm,and_left_comm,and_assoc]
  rw [hd'] at hk
  have h := twin_estimate w hw hc hne crit h3 ih hp ha hb hd sa sb (X := {x})
    (disjoint_singleton_left.mpr (mem_sdiff.mp hx).2)
    (singleton_subset_iff.mpr (mem_sdiff.mp hx).1) hk hcrit
  have hdeg : (positions H {x}).card = deg H x := by
    unfold positions deg
    rw [card_sigma,card_filter]
    apply sum_congr rfl
    intro e _
    by_cases hm : x ∈ e <;> simp [hm]
  rw [card_singleton,hdeg] at h
  have htau : tau H = tau K + 6 := by
    rw [heq,ht]
    exact twin_drop w hw hc hne crit h3 ih hp he ha hb hd sa sb
  omega

theorem Valid.pair (ha : Valid O H a) {x y : α} (hx : x ∈ a.2) (hy : y ∈ a.2) :
    ∃ u ∈ verts a.1 \ a.2, ∃ U : Finset α, U.card ≤ 3 ∧ x ∈ U ∧ y ∈ U ∧
      IsTransversal a.1 (insert u U) := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  rw [hI] at hx hy
  rw [hE,hI]
  obtain ⟨u,hu,U,_,hU,hx',hy',ht⟩ := prescribe_two k g hx hy
  exact ⟨u,end_support (Subset.refl (edges k g)) hg hu,U,hU,hx',hy',ht⟩

theorem intact_end_degree (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) (ha : Valid O H a) (sa : score H a.1 a.2 = 2)
    {x : α} (hx : x ∈ verts a.1 \ a.2) : 2 ≤ deg H x := by
  have hav : Available (del H a.2) x := by
    obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := ha
    rw [hE] at ho hb
    rw [hE,hI] at sa hx
    change 2 - (contacts H k g).card = 2 at sa
    rw [hI]
    exact scored_exterior_available w hw hc hne crit h3 ih hpos hg ho hb (by omega)
      x (sdiff_subset_sdiff (verts_mono hb) (Subset.refl _) hx)
  obtain ⟨T,hT,hxT⟩ := hav
  have hv : x ∈ verts (del H a.2) := by
    by_contra h
    have hh : IsTransversal (del H a.2) (T.erase x) := by
      intro e he
      obtain ⟨y,hy⟩ := hT.1 e he
      obtain ⟨hye,hyT⟩ := mem_inter.mp hy
      exact ⟨y,mem_inter.mpr ⟨hye,mem_erase.mpr
        ⟨fun heq => h (mem_verts_of_mem he (heq ▸ hye)),hyT⟩⟩⟩
    have := tau_le_card hh
    have := card_erase_lt_of_mem hxT
    have := hT.2
    omega
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (mem_sdiff.mp hx).1
  obtain ⟨f,hf,hxf⟩ := in_verts_iff.mp hv
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  have heH := ha.2.1 he
  have hne' : e ≠ f := fun heq => (ha.intact_iff sa heH).mp he (heq.symm ▸ hf')
  have hsub : ({e,f} : System α) ⊆ H.filter (x ∈ ·) :=
    insert_subset (mem_filter.mpr ⟨heH,hxe⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,hxf⟩))
  simpa [card_pair hne',deg] using card_le_card hsub

/-- A pair within one intact block plus a singleton within another one.
The family tested here need not maximize the score. -/
theorem twin_two_one (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 2 ≤ excess (value w H) (amount H P))
    {Q : Finset (Occ α)} (hq : Family O H Q) :
    TwoOne H Q Prod.fst Prod.snd := by
  intro a ha b hb hab sa sb x hx y hy z hz
  have hd : Disjoint a.2 b.2 := hq.2 ha hb hab
  have va := hq.1 _ ha
  have vb := hq.1 _ hb
  obtain ⟨u,hu,U,hU,hxU,hyU,htr⟩ := va.pair hx hy
  have hdu := intact_end_degree w hw hc hne crit h3 ih
    ((nonnegative_iff hp).mpr (by omega)) va sa hu
  have hu' : u ∈ verts H \ (a.2 ∪ b.2) := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨verts_mono va.2.1 hu,fun hm => ?_⟩
    obtain ⟨e,he,hue⟩ := in_verts_iff.mp hu
    have heb : e ∈ b.1 := (vb.intact_iff sb (va.2.1 he)).mpr
      (fun h => disjoint_left.mp h hue ((mem_union.mp hm).resolve_left hn))
    exact disjoint_left.mp (va.disjoint_base vb hd h3) he heb
  have h0 : 0 ≤ excess (value w H) (amount H P) := by omega
  obtain ⟨T,hT,huT⟩ := twin_available w hw hc hne crit h3 ih hp h0 va vb hd sa sb hu' (by omega)
  obtain ⟨V,hV,hzV,hv⟩ := vb.single hz
  have hl := twin_lower w hw hc hne crit h3 ih hp h0 va vb hd sa sb
  have hut := isTransversal_mono (insert_subset (mem_union_right U huT) subset_union_left) htr
  refine ⟨_,twin_complete va vb sa sb hl hT hU hV hut hv,?_⟩
  simp [insert_subset_iff,hxU,hyU,hzV]

/-- Prescribe one point on each of two intact blocks and one exterior
point of degree at least two. -/
theorem twin_plus_one (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 2 ≤ excess (value w H) (amount H P))
    (ha : Valid O H a) (hb : Valid O H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {x y z : α} (hx : x ∈ a.2) (hy : y ∈ b.2)
    (hz : z ∈ verts H \ (a.2 ∪ b.2)) (hdz : 2 ≤ deg H z) :
    CanPrescribe H {x,y,z} := by
  have h0 : 0 ≤ excess (value w H) (amount H P) := by omega
  obtain ⟨T,hT,hzT⟩ := twin_available w hw hc hne crit h3 ih hp h0 ha hb hd sa sb hz (by omega)
  obtain ⟨U,hU,hxU,hu⟩ := ha.single hx
  obtain ⟨V,hV,hyV,hv⟩ := hb.single hy
  have hl := twin_lower w hw hc hne crit h3 ih hp h0 ha hb hd sa sb
  refine ⟨_,twin_complete ha hb sa sb hl hT hU hV (isTransversal_mono subset_union_left hu) hv,?_⟩
  simp [insert_subset_iff,hxU,hyV,hzT]

theorem twin_three_blocks (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : 2 ≤ excess (value w H) (amount H P))
    {Q : Finset (Occ α)} (hq : Family O H Q)
    (hint : ∀ a ∈ Q, score H a.1 a.2 = 2) :
    ThreeBlocks H Q Prod.snd := by
  intro a ha b hb c hC hab hac hbc x hx y hy z hz
  have hd : Disjoint (a.2 ∪ b.2) c.2 :=
    disjoint_union_left.mpr ⟨hq.2 ha hC hac,hq.2 hb hC hbc⟩
  have vc := hq.1 _ hC
  exact twin_plus_one w hw hc hne crit h3 ih hp he (hq.1 _ ha) (hq.1 _ hb)
    (hq.2 ha hb hab) (hint _ ha) (hint _ hb) hx hy
    (mem_sdiff.mpr ⟨vc.support hz,fun hm => disjoint_left.mp hd hm hz⟩) (vc.degree hz)

/-- The full extra unit in Lemma 5 now needs just the defective-pair
assertion at excess one, in addition to the weak numerical induction.
No triple-prescription hypothesis is needed. -/
theorem twin_piece (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (s : K ⊂ H) (ck : Critical K) (co : Connected K)
    {P : Finset (Occ α)} (hp : Maximizing O K P)
    (hdef : excess (value w K) (amount K P) = 1 → DefectivePairs K P Prod.fst Prod.snd) :
    ∃ c : ℕ, Slots H K c ∧ 2 * value w K + 1 ≤
      (amount H P : ℤ) + c + (incidences H K).card := by
  have hk : ∀ e ∈ K, e.Nonempty := fun e he => hne _ (s.1 he)
  have hw' : ∀ e ∈ K, 2 ≤ w e := fun e he => hw _ (s.1 he)
  have h3' : ∀ e ∈ K, e.card ≤ 3 := fun e he => h3 _ (s.1 he)
  have ih' : ∀ C ⊂ K, Critical C → Connected C → Core w O C :=
    fun C hC => ih C (lt_trans hC s)
  obtain ⟨hbound,hint⟩ := ih K s ck co P hp
  have hi : 0 ≤ excess (value w K) (amount K P) → IntactPairs K P Prod.fst Prod.snd :=
    fun hnn => weak_intact w hw' co hk ck h3' ((nonnegative_iff hp).mpr hnn) ih' P hp.1
  have hone := one ck hk H
  rcases hbound with hbound|⟨hv,hz,hcomp⟩
  · by_cases he : excess (value w K) (amount K P) = 2
    · have hI := hint he
      refine piece_slots (P := P) (F := Prod.fst) (I := Prod.snd) w hc hne crit s co.1 ck
        (fun _ h => (hp.1.1 _ h).2.1) (fun _ h => (hp.1.1 _ h).support) hp.1.2
        (Or.inl hbound) (fun h => ⟨hi h,?_⟩) (fun _ => ⟨?_,?_⟩) hint
      · intro a ha b hb _ hs
        have := hI a ha
        omega
      · exact twin_three_blocks w hw' co hk ck h3' ih' hp he.ge hp.1 hI
      exact twin_two_one w hw' co hk ck h3' ih' hp he.ge hp.1
    obtain ⟨D,hdis,hD⟩ := Packing.charges (F := Prod.fst) s.1
      (fun a ha => (hp.1.1 _ ha).2.1) hp.1.2
    have hsub : P.biUnion D ⊆ incidences H K := by
      intro p h
      obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp h
      exact positions_subset _ ((hp.1.1 _ ha).support) ((hD _ ha).1 hp')
    have hmem : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ a.2 := by
      intro a ha p h
      exact (mem_inter.mp (mem_sigma.mp ((hD a ha).1 h)).2).2
    have hsum : amount H P + (P.biUnion D).card = amount K P := by
      unfold amount total
      rw [card_biUnion hdis, ← sum_add_distrib]
      exact sum_congr rfl fun a ha => (hD a ha).2
    have hcard := card_le_card hsub
    by_cases hlow : 2 * value w K + 1 ≤ (amount H P : ℤ) + 1 + (incidences H K).card
    · exact ⟨1,hone,by omega⟩
    unfold excess at hbound he
    have hex : excess (value w K) (amount K P) = 1 := by unfold excess; omega
    have hfull : P.biUnion D = incidences H K := eq_of_subset_of_card_le hsub (by omega)
    have hsize : ∀ a ∈ P, (D a).card ≤ score K a.1 a.2 := by
      intro a ha
      have := (hD a ha).2
      omega
    exact ⟨2,charge_pair hone (hi (by omega)) (hdef hex) hmem hsize hfull.ge,by omega⟩
  have h2 := compatible_slots hone hcomp
  have := h2.strict hc hne crit s co.1
  exact ⟨2,h2,by omega⟩

end JSP621.Score
