module
public import JSP621.MixFinish

/-! Sharp exterior availability with any two scored blocks. Losing
a unit of score to an extra contact costs exactly one incidence in
the deletion count. This permits either block to be defective. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b : Occ α}
  {P : Finset (Occ α)} {x y z : α}

theorem Valid.sixteen (ha : Valid H H a) (cl : InA H) :
    18 ≤ (∑ x ∈ a.2, deg H x) + score H a.1 a.2 := by
  have add := positions_add ha.2.1 (empty_subset _) a.2
  rw [sdiff_empty,sdiff_empty] at add
  rw [← incidence_degree,add]
  have b : (positions a.1 a.2).card + 2 ≥ 18 := by
    have h := ha.away (show Disjoint (verts a.1 \ a.2) a.2 from sdiff_disjoint)
    have sub : a.2 ⊆ verts a.1 :=
      (show Valid H a.1 a from ⟨ha.1,Subset.refl _,ha.2.2⟩).support
    rw [incidence_degree] at h
    have eq := sum_sdiff (f := deg a.1) sub
    have s := sum_deg_eq (cl.mono ha.2.1).1
    rw [ha.six] at s
    rw [incidence_degree]
    omega
  unfold score
  omega

theorem Valid.scored_add (ha : Valid H H a) (sa : 0 < score H a.1 a.2)
    {Q : Finset (Occ α)} (hf : Family H H Q) (hd : ∀ c ∈ Q, Disjoint a.2 c.2) :
    Family H H (insert a Q) ∧ amount H (insert a Q) = score H a.1 a.2 + amount H Q := by
  by_cases h : score H a.1 a.2 = 2
  · rw [h]
    exact ha.add_intact h hf hd
  have ub : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  obtain ⟨_,_,d⟩ := ha.defect (by omega)
  rw [d.one]
  exact d.add hf hd

theorem Step.scored_drop (h : Step H H P) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : 0 < score H a.1 a.2) (sb : 0 < score H b.1 b.2)
    (hx' : x ∈ verts H \ (a.2 ∪ b.2)) (dx : 2 ≤ deg H x) :
    tau (del H ({x} ∪ (a.2 ∪ b.2))) + 7 ≤ tau H := by
  let X : Finset α := {x}
  have hx : Disjoint X (a.2 ∪ b.2) := disjoint_singleton_left.mpr (mem_sdiff.mp hx').2
  have hxv : X ⊆ verts H := singleton_subset_iff.mpr (mem_sdiff.mp hx').1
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
  have lost : X ∪ (a.2 ∪ b.2) ⊆ verts H \ verts K := by
    intro p hp
    exact mem_sdiff.mpr ⟨(union_subset hxv (union_subset ha.support hb.support)) hp,
      disjoint_right.mp hv hp⟩
  have low := sum_le_sum_of_subset (f := deg H) lost
  rw [sum_union hx,sum_union hd,show X = {x} by rfl,sum_singleton] at low
  have := lost_budget h.ha hs
  have := ha.sixteen h.ha
  have := hb.sixteen h.ha
  have hcap : (∑ C ∈ comps K, c C) + 10 ≤ (H \ K).card + (comps K).card := by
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
  obtain ⟨hb',eb⟩ := hb.scored_add sb hf (fun _ h => (dis _ h).mono_left subset_union_right)
  have dis' : ∀ c ∈ insert b ((comps K).biUnion R), Disjoint a.2 c.2 := by
    intro c hc'
    rcases mem_insert.mp hc' with rfl|hm
    · exact hd
    exact (dis _ hm).mono_left subset_union_left
  obtain ⟨ha',ea⟩ := ha.scored_add sa hb' dis'
  have ht := h.hp.2.2 _ ha'
  rw [ea,eb,heq] at ht
  change score H a.1 a.2 + (score H b.1 b.2 + ∑ C ∈ comps K, r C) ≤ amount H P at ht
  have hcard := card_verts_eq_del (union_subset hxv (union_subset ha.support hb.support))
  rw [card_union_of_disjoint hx,card_union_of_disjoint hd,ha.seven,hb.seven] at hcard
  have := card_le_card (verts_mono hk)
  have := card_sdiff_add_card_eq_card hs
  have := positions_bound H K
  rw [show X.card = 1 from card_singleton _] at hcard
  unfold gap excess at he
  rw [ordinary_value] at hsum he
  rw [← tk]
  omega



def Ready (H : System α) (a : Occ α) (x : α) : Prop :=
  ∃ U : Finset α, U.card ≤ 3 ∧ x ∈ U ∧ ∀ e ∈ H, ¬ Disjoint e a.2 → (e ∩ U).Nonempty

theorem Valid.ready (ha : Valid H H a) (sa : score H a.1 a.2 = 2)
    (hx : x ∈ a.2) : Ready H a x := by
  obtain ⟨U,hU,hxU,hu⟩ := ha.single hx
  exact ⟨U,hU,hxU,fun _ he h => hu _ ((ha.intact_iff sa he).mpr h)⟩

theorem Valid.hard (ha : Valid H H a) (sa : 0 < score H a.1 a.2)
    (hx : x ∈ a.2) (bad : ¬ Ready H a x) :
    ∃ f u, Defect H H a f u ∧ ¬ Easy a u x := by
  have ne : score H a.1 a.2 ≠ 2 := fun h => bad (ha.ready h hx)
  have ub : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  obtain ⟨f,u,d⟩ := ha.defect (by omega)
  refine ⟨f,u,d,?_⟩
  rintro ⟨U,hU,hxU,hu,hh⟩
  apply bad
  refine ⟨U,hU,hxU,?_⟩
  intro e he hd
  by_cases h : e ∈ a.1
  · exact hh e h
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hd
  rw [(d.unique (mem_sdiff.mpr ⟨he,h⟩) hp hp').1]
  exact ⟨u,mem_inter.mpr ⟨d.hit,hu⟩⟩

theorem Step.two_ready (h : Step H H P) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : 0 < score H a.1 a.2) (sb : 0 < score H b.1 b.2)
    (ra : Ready H a x) (rb : Ready H b y)
    (hz : z ∈ verts H \ (a.2 ∪ b.2)) (dz : 2 ≤ deg H z) :
    CanPrescribe H {x,y,z} := by
  have drop := h.scored_drop he ha hb hd sa sb hz dz
  obtain ⟨U,hU,hxU,hu⟩ := ra
  obtain ⟨V,hV,hyV,hv⟩ := rb
  obtain ⟨S,hS,_⟩ := exists_tauSet
    (h.ha.mono (del_subset H ({z} ∪ (a.2 ∪ b.2)))).edges_nonempty
  have tr : IsTransversal H (insert z ((U ∪ V) ∪ S)) := by
    intro e hem
    by_cases hz : z ∈ e
    · exact ⟨z,by simp [hz]⟩
    by_cases ha : Disjoint e a.2
    · by_cases hb : Disjoint e b.2
      · exact isTransversal_mono (subset_union_right.trans (subset_insert _ _)) hS.1 _
          (mem_filter.mpr ⟨hem,disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr hz,
            disjoint_union_right.mpr ⟨ha,hb⟩⟩⟩)
      exact (hv e hem hb).mono (inter_subset_inter (Subset.refl _)
        (subset_union_right.trans (subset_union_left.trans (subset_insert _ _))))
    exact (hu e hem ha).mono (inter_subset_inter (Subset.refl _)
      (subset_union_left.trans (subset_union_left.trans (subset_insert _ _))))
  refine ⟨_,⟨tr,le_antisymm ?_ (tau_le_card tr)⟩,by simp [insert_subset_iff,hxU,hyV]⟩
  have := hS.2
  have := card_insert_le z ((U ∪ V) ∪ S)
  have := card_union_le (U ∪ V) S
  have := card_union_le U V
  omega
end JSP621.Score
