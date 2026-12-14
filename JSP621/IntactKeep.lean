module
public import JSP621.ThreeLinks

/-!
A critical reduction after an intact deletion retains every other
disjoint intact block. The finite fact used here is that omitting any
base edge gives a two-point completion with just one external end.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {a b : Occ α} {P Q : Finset (Occ α)}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem omitted_table : ∀ k : Fin 3, ∀ e ∈ base k, ∃ z ∈ ends,
    ∃ S ∈ interior.powersetCard 2, ∀ f ∈ base k, f ≠ e → ∃ i ∈ f, i ∈ insert z S := by
  decide +kernel

theorem Valid.omitted (ha : Valid O H a) {e : Finset α} (he : e ∈ a.1) :
    ∃ z ∈ verts a.1 \ a.2, ∃ U : Finset α, U.card ≤ 2 ∧
      IsTransversal (a.1.erase e) (insert z U) := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := (show Valid O H a from ha)
  rw [ha.ends hE hI hg,hE]
  rw [hE] at he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨z,hz,S,hs,hit⟩ := omitted_table k f hf
  refine ⟨g z,mem_image_of_mem _ hz,S.image g,card_image_le.trans (mem_powersetCard.mp hs).2.le,?_⟩
  intro e he
  obtain ⟨hne,hm⟩ := mem_erase.mp he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  obtain ⟨i,hi,hz⟩ := hit t ht (fun he => hne (he ▸ rfl))
  refine ⟨g i,mem_inter.mpr ⟨mem_image_of_mem _ hi,?_⟩⟩
  rw [← image_insert]
  exact mem_image_of_mem _ hz

theorem Valid.end_away (ha : Valid O H a) (hb : Valid O H b)
    (dis : Disjoint a.2 b.2) (h3 : ∀ e ∈ H, e.card ≤ 3) (sb : score H b.1 b.2 = 2)
    {z : α} (hz : z ∈ verts a.1 \ a.2) : z ∈ verts H \ (a.2 ∪ b.2) := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨verts_mono ha.2.1 hu,fun hm => ?_⟩
  obtain ⟨e,he,hue⟩ := in_verts_iff.mp hu
  have heb : e ∈ b.1 := (hb.intact_iff sb (ha.2.1 he)).mpr
    (fun h => disjoint_left.mp h hue ((mem_union.mp hm).resolve_left hn))
  exact disjoint_left.mp (ha.disjoint_base hb dis h3) he heb

theorem Step.keep_intact (h : Step H H P) (eq : gap H P = 2)
    (ha : Valid H H a) (hb : Valid H H b) (dis : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    (hk : K ⊆ del H a.2) (tk : tau K = tau (del H a.2)) :
    Valid K K b ∧ score K b.1 b.2 = 2 := by
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  have hn := h.ha.edges_nonempty
  have h0 : 0 ≤ excess (value unitCost H) (amount H P) := by change 0 ≤ gap H P; omega
  have ht : tau H = tau K + 3 := by
    rw [tk]
    obtain ⟨_,hb,k,g,hg,hE,hI⟩ := ha
    rw [hE] at hb
    rw [hI]
    rw [hE,hI] at sa
    change 2 - (contacts H k g).card = 2 at sa
    exact Block.drop h.cr hn hg hb (by omega)
  have hsub : b.1 ⊆ K := by
    intro e he
    by_contra hm
    obtain ⟨z,hz,U,hU,htr⟩ := hb.omitted he
    have hv := hb.end_away ha dis.symm h3 sa hz
    rw [union_comm] at hv
    have dz := intact_end_degree unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih
      ((nonnegative_iff h.hp).mpr h0) hb sb hz
    have eq' : excess (value unitCost H) (amount H P) = 2 := eq
    obtain ⟨T,hT,hzT⟩ := JSP621.Score.twin_available unitCost (fun _ _ => le_rfl) h.co hn h.cr h3
      h.ih h.hp h0 ha hb dis sa sb hv (by omega)
    have hhit : IsTransversal K (T ∪ U) := by
      intro f hf
      obtain ⟨hf',hda⟩ := mem_filter.mp (hk hf)
      by_cases hdb : Disjoint f b.2
      · exact isTransversal_mono subset_union_left hT.1 _
          (mem_filter.mpr ⟨hf',disjoint_union_right.mpr ⟨hda,hdb⟩⟩)
      have hfb := (hb.intact_iff sb hf').mpr hdb
      exact isTransversal_mono (insert_subset (mem_union_left _ hzT) subset_union_right) htr _
        (mem_erase.mpr ⟨fun heq => hm (heq ▸ hf),hfb⟩)
    have := tau_le_card hhit
    have := card_union_le T U
    have := hT.2
    have := twin_drop unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih h.hp h0 ha hb dis sa sb
    omega
  refine ⟨⟨hsub,hsub,hb.2.2⟩,?_⟩
  unfold score at sb ⊢
  rw [positions_add (hk.trans (del_subset _ _)) hsub] at sb
  omega

/-- Use the defective-pair assertion at excess zero only for this step.
It rules out two charged, incompatible positions on that boundary. -/
def PairsZero (H : System α) : Prop :=
  ∀ K ⊂ H, Critical K → Connected K → ∀ Q, Maximizing H K Q → gap K Q = 0 →
    DefectivePairs K Q Prod.fst Prod.snd

theorem FirstQ.zero_pairs (h : FirstQ H) (mb : MarkBound α (size H)) : PairsZero H :=
  fun _ s cr co _ hp he => mark_pair_step h mb h.cl le_rfl s cr co hp he.ge

theorem PairsZero.sub (h : PairsZero H) (sub : K ⊆ H) : PairsZero K := by
  intro D s cr co Q hp he
  have hp' : Maximizing H D Q := by
    refine ⟨⟨fun _ hm => ⟨(hp.1.1 _ hm).1.trans sub,(hp.1.1 _ hm).2⟩,hp.1.2⟩,hp.2.1,?_⟩
    intro R hR
    exact hp.2.2 _ ⟨fun _ hm => ⟨(hR.1 _ hm).2.1.trans s.1,(hR.1 _ hm).2⟩,hR.2⟩
  exact h D (lt_of_lt_of_le s sub) cr co Q hp' he

theorem TightCut.positive (h : TightCut H K a P) (st : Step H H P) (pz : PairsZero H)
    (ck : Critical K) (hq : Maximizing H K Q) : 1 ≤ gap K Q := by
  obtain ⟨D,_,hD,hs,hu⟩ := h.charged hq
  have hn := st.ha.edges_nonempty
  have kn := (st.ha.mono h.strict.1).edges_nonempty
  have hstrict : ∀ c, Slots H K c → c < (links H K).card := by
    intro c hc
    have ht := strict_matching st.co hn st.cr {K} (fun _ => c) (singleton_nonempty _)
      (by simpa using And.intro h.co.1 h.strict) (by simp) (by simpa using hc.capacity)
    simpa using ht
  have hone := one ck kn H
  have := hstrict 1 hone
  by_contra! neg
  have hz : gap K Q = 0 := by omega
  have hfull := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
    (show (incidences H K \ Q.biUnion D).card = 0 by omega))
  have hpos : Nonnegative unitCost H K := (nonnegative_iff hq).mpr hz.ge
  have hi := weak_intact unitCost (fun _ _ => le_rfl) h.co kn ck
    (fun _ he => ((st.ha.mono h.strict.1).1.card3 _ he).le) hpos
    (fun C hc => st.ih C (lt_trans hc h.strict)) Q hq.1
  have h2 := charge_pair hone hi (pz K h.strict ck h.co Q hq hz)
    (fun _ hb _ hp => (mem_inter.mp (mem_sigma.mp ((hD _ hb).1 hp)).2).2)
    (fun _ hb => (hD _ hb).2) hfull
  have := hstrict 2 h2
  omega

end JSP621.Score
