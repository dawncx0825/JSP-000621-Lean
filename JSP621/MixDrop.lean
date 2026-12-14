module
public import JSP621.MixData

/-! A mixed pair of disjoint blocks costs at least seven
when deleting a free end of the intact one as well. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b : Occ α} {P : Finset (Occ α)}

variable {x y u : α} {f : Finset α}
theorem Step.mix_drop (h : Step H H P) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (d : Defect H H b f u)
    (hend : x ∈ verts a.1 \ a.2) (outside : x ∉ b.2) :
    tau (del H ({x} ∪ (a.2 ∪ b.2))) + 7 ≤ tau H := by
  let X : Finset α := {x}
  have hx : Disjoint X (a.2 ∪ b.2) := disjoint_singleton_left.mpr
    (fun hm => (mem_union.mp hm).elim (mem_sdiff.mp hend).2 outside)
  have hxv : X ⊆ verts H := singleton_subset_iff.mpr (verts_mono ha.2.1 (mem_sdiff.mp hend).1)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H (X ∪ (a.2 ∪ b.2)))).edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  obtain ⟨hm,hl,hi⟩ := twin_budget ha hb hd h3 hx hk
  have hs := hk.trans (del_subset _ _)
  have hsub : K ⊂ H := by
    refine ⟨hs,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hm
    omega
  have kn := (h.ha.mono hs).edges_nonempty
  have hn := h.ha.edges_nonempty
  choose! R hR using fun C (hc : C ∈ comps K) =>
    h.pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
      (ck.component kn hc) (component_connected kn hc)
  let r := fun C => amount H (R C)
  have hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2*value unitCost C + 1 ≤ (r C : ℤ) + c + (incidences H C).card :=
    fun C hc => twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
      h3 h.ih (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
      (ck.component kn hc) (component_connected kn hc) (hR _ hc).1 (hR _ hc).2
  choose! c hc using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hC => (hc C hC).2)
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost kn, ← Nat.cast_sum,
    sum_const,nsmul_eq_mul,mul_one] at hsum
  have hv := (disjoint_verts_del H _).mono_left (verts_mono hk)
  have dA : Disjoint (verts K) a.2 := hv.mono_right (subset_union_left.trans subset_union_right)
  have dB : Disjoint (verts K) b.2 := hv.mono_right (subset_union_right.trans subset_union_right)
  have xK : x ∉ verts K := fun hv' => disjoint_left.mp hv hv' (mem_union_left _ (mem_singleton_self _))
  have sub : a.1 ∪ b.1 ⊆ H \ K := by
    intro e hE
    rcases mem_union.mp hE with hm|hm
    · refine mem_sdiff.mpr ⟨ha.2.1 hm,fun hn => ?_⟩
      have dd : Disjoint e a.2 := disjoint_left.mpr fun _ hh =>
        disjoint_left.mp dA (mem_verts_of_mem hn hh)
      have := ha.two_inside hm
      rw [disjoint_iff_inter_eq_empty.mp dd,card_empty] at this
      omega
    refine mem_sdiff.mpr ⟨hb.2.1 hm,fun hn => ?_⟩
    have dd : Disjoint e b.2 := disjoint_left.mpr fun _ hh =>
      disjoint_left.mp dB (mem_verts_of_mem hn hh)
    have := hb.two_inside hm
    rw [disjoint_iff_inter_eq_empty.mp dd,card_empty] at this
    omega
  have sharp : (links H K).card + 9 ≤ (H \ K).card := by
    let W := positions a.1 (verts K) ∪ positions b.1 (verts K)
    have lw : W.card ≤ 3 := by
      have h := ha.away_erase hend dA
      rw [erase_eq_of_notMem xK] at h
      exact (card_union_le _ _).trans (Nat.add_le_add h (hb.away dB))
    have sub' : links H K ⊆ ((H \ K) \ (a.1 ∪ b.1)) ∪ W.image Sigma.fst := by
      intro e hE
      obtain ⟨hm,z,hz⟩ := mem_filter.mp hE
      by_cases he : e ∈ a.1 ∪ b.1
      · refine mem_union_right _ (mem_image.mpr ⟨⟨e,z⟩,?_,rfl⟩)
        exact mem_union.mpr ((mem_union.mp he).imp (fun h => mem_sigma.mpr ⟨h,hz⟩)
          (fun h => mem_sigma.mpr ⟨h,hz⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨hm,he⟩)
    have h1 := ((card_le_card sub').trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_image_le _)
    have h2 := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint (ha.disjoint_base hb hd h3),ha.six,hb.six] at h2
    omega
  have hcap : (∑ C ∈ comps K, c C) + 11 ≤ (H \ K).card + (comps K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]
      omega
    have hl' : (∑ C ∈ comps K, c C) < (links H K).card :=
      (strict_matching h.co hn h.cr _ c he
        (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
          (isClosedIn_of_mem_comps hC).1 hsub⟩)
        (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
        (fun _ hC => (hc _ hC).1.capacity)).trans_le (links_bound H K)
    have := he.card_pos
    omega
  obtain ⟨hf,heq⟩ := join_families (Q := R) hs (fun _ hC => (hR _ hC).1.1)
  have dis : ∀ c ∈ (comps K).biUnion R, Disjoint (a.2 ∪ b.2) c.2 := by
    intro c hc'
    obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hc'
    exact hv.symm.mono subset_union_right
      (((hR _ hC).1.1.1 _ hm).support.trans (verts_mono (isClosedIn_of_mem_comps hC).1))
  obtain ⟨hb',eb⟩ := d.add hf (fun _ h => (dis _ h).mono_left subset_union_right)
  have dis' : ∀ c ∈ insert b ((comps K).biUnion R), Disjoint a.2 c.2 := by
    intro c hc'
    rcases mem_insert.mp hc' with rfl|hm
    · exact hd
    exact (dis _ hm).mono_left subset_union_left
  obtain ⟨ha',ea⟩ := ha.add_intact sa hb' dis'
  have ht := h.hp.2.2 _ ha'
  rw [ea,eb,heq] at ht
  change 2 + (1 + ∑ C ∈ comps K, r C) ≤ amount H P at ht
  have hcard := card_verts_eq_del (union_subset hxv (union_subset ha.support hb.support))
  rw [card_union_of_disjoint hx,card_union_of_disjoint hd,ha.seven,hb.seven] at hcard
  have := card_le_card (verts_mono hk)
  have := card_sdiff_add_card_eq_card hs
  have := positions_bound H K
  have hx2 := intact_end_degree unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih
    ((nonnegative_iff h.hp).mpr (show 0 ≤ gap H P by omega)) ha sa hend
  rw [incidence_degree,show X = {x} from rfl,sum_singleton] at hi
  rw [show X.card = 1 from card_singleton _] at hcard
  unfold gap excess at he
  rw [ordinary_value] at hsum he
  rw [← tk]
  omega



theorem Valid.both_ends (ha : Valid H H a) :
    ∃ U : Finset α, U.card ≤ 2 ∧ IsTransversal a.1 ((verts a.1 \ a.2) ∪ U) := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := (show Valid H H a from ha)
  obtain ⟨U,hU⟩ := attained k Block.ends (mem_powerset.mpr (Subset.refl _))
  obtain ⟨_,hc,hh⟩ := mem_optima.mp hU
  have h2 : U.card = 2 := hc.trans (by decide)
  refine ⟨U.image g,card_image_le.trans h2.le,?_⟩
  rw [ha.ends hE hI hg,hE]
  exact hits_image hh g subset_union_left subset_union_right

theorem Valid.intact_drop (ha : Valid H H a) (sa : score H a.1 a.2 = 2)
    (cr : Critical H) (hn : ∀ e ∈ H, e.Nonempty) :
    tau H = tau (del H a.2) + 3 := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := ha
  rw [hE] at hb
  rw [hE,hI] at sa
  change 2 - (contacts H k g).card = 2 at sa
  rw [hI]
  exact Block.drop cr hn hg hb (by omega)

theorem Valid.ends_miss (ha : Valid H H a) (sa : score H a.1 a.2 = 2)
    (cr : Critical H) (hn : ∀ e ∈ H, e.Nonempty)
    {U : Finset α} (ht : IsTauSet (del H a.2) U) : ¬ verts a.1 \ a.2 ⊆ U := by
  intro all
  obtain ⟨S,hs,hS⟩ := ha.both_ends
  have tr : IsTransversal H (U ∪ S) := by
    intro e he
    by_cases h : Disjoint e a.2
    · exact isTransversal_mono subset_union_left ht.1 _ (mem_filter.mpr ⟨he,h⟩)
    exact isTransversal_mono (union_subset_union all (Subset.refl _)) hS _ ((ha.intact_iff sa he).mpr h)
  have := ha.intact_drop sa cr hn
  have := tau_le_card tr
  have := ht.2
  have := card_union_le U S
  omega

theorem Step.mix_easy (h : Step H H P) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (d : Defect H H b f u)
    (hend : x ∈ verts a.1 \ a.2) (outside : x ∉ b.2) (easy : Easy b u y) :
    CanPrescribe (del H a.2) {x,y} := by
  have hlow := h.mix_drop he ha d.valid hd sa d hend outside
  obtain ⟨S,hS,_⟩ := exists_tauSet
    (h.ha.mono (del_subset H ({x} ∪ (a.2 ∪ b.2)))).edges_nonempty
  obtain ⟨U,hU,hy,hu,hu'⟩ := easy
  have hit : IsTransversal (del H a.2) (insert x (U ∪ S)) := by
    intro e hem
    obtain ⟨hem,hda⟩ := mem_filter.mp hem
    by_cases hx : x ∈ e
    · exact ⟨x,by simp [hx]⟩
    by_cases hdb : Disjoint e b.2
    · exact isTransversal_mono (subset_union_right.trans (subset_insert _ _)) hS.1 _
        (mem_filter.mpr ⟨hem,disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr hx,
          disjoint_union_right.mpr ⟨hda,hdb⟩⟩⟩)
    by_cases hb : e ∈ b.1
    · exact isTransversal_mono (subset_union_left.trans (subset_insert _ _)) hu' e hb
    obtain ⟨w,hw,hw'⟩ := not_disjoint_iff.mp hdb
    have ef := (d.unique (mem_sdiff.mpr ⟨hem,hb⟩) hw hw').1
    exact ⟨u,mem_inter.mpr ⟨ef.symm ▸ d.hit,mem_insert_of_mem (mem_union_left _ hu)⟩⟩
  refine ⟨_,⟨hit,le_antisymm ?_ (tau_le_card hit)⟩,by simp [insert_subset_iff,hy]⟩
  have := ha.intact_drop sa h.cr h.ha.edges_nonempty
  have := card_insert_le x (U ∪ S)
  have := card_union_le U S
  have := hS.2
  omega

theorem Step.mix_outside (h : Step H H P) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (d : Defect H H b f u) :
    Disjoint (verts a.1 \ a.2) b.2 := by
  have contact : ∀ z ∈ verts a.1 \ a.2, z ∈ b.2 → z = u := by
    intro z hz hz'
    obtain ⟨e,hem,hz⟩ := in_verts_iff.mp (mem_sdiff.mp hz).1
    have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
    exact (d.unique (mem_sdiff.mpr ⟨ha.2.1 hem,
      disjoint_left.mp (ha.disjoint_base d.valid hd h3) hem⟩) hz hz').2
  apply disjoint_left.mpr
  intro y hy hy'
  have eq := contact y hy hy'
  subst y
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((verts a.1 \ a.2).erase u).card by
    rw [card_erase_of_mem hy,ha.end_count];decide)
  obtain ⟨nx,hx⟩ := mem_erase.mp hx
  have out : x ∉ b.2 := fun h => nx (contact x hx h)
  obtain ⟨U,_,hU,hu,hit⟩ := d.complete
  obtain ⟨S,hS,sub⟩ := h.mix_easy he ha hd sa d hx out (y := u) ⟨U,hU,hu,hu,hit⟩
  apply ha.ends_miss sa h.cr h.ha.edges_nonempty hS
  have eq' := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [ha.end_count,card_pair nx])
  rwa [← eq']

end JSP621.Score
