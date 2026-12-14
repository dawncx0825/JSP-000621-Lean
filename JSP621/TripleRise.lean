module
public import JSP621.TripleAgenda

/-! Failure of a prescription raises the cost when the exterior
requirements are inserted. Take a minimal subfamily exhibiting a rise. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H L : System α} {P A : Finset (Occ α)}
  {a b : Occ α} {p : Occ α → α} {x y z : α} {f j T : Finset α}

theorem critical_increment (hn : ∀ e ∈ H, e.Nonempty) {k : ℕ} (hi : k < tau H) :
    ∃ L ⊆ H, tau L = k + 1 ∧ Critical L := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ex : ∃ e ∈ H, k < tau (H.erase e)
    · obtain ⟨e,he,lt⟩ := ex
      obtain ⟨L,hl,te,ce⟩ := ih _ (erase_ssubset he)
        (fun _ h => hn _ (mem_of_mem_erase h)) lt
      exact ⟨_,hl.trans (erase_subset _ _),te,ce⟩
    push Not at ex
    refine ⟨_,Subset.refl H,?_,fun e h => (ex _ h).trans_lt hi⟩
    have ne : H.Nonempty := by
      by_contra! ee
      have low : tau H ≤ (∅ : Finset α).card := tau_le_card (by rw [ee]; intro e he;simp at he)
      rw [card_empty] at low;omega
    obtain ⟨e,he⟩ := ne
    obtain ⟨x,hx⟩ := hn _ he
    obtain ⟨U,hU,_⟩ := exists_tauSet (E := H.erase e) (fun _ h => hn _ (mem_of_mem_erase h))
    have tr : IsTransversal H (insert x U) := by
      intro f hf
      by_cases eq : f = e
      · exact ⟨x,mem_inter.mpr ⟨eq.symm ▸ hx,mem_insert_self _ _⟩⟩
      exact isTransversal_mono (subset_insert _ _) hU.1 _ (mem_erase.mpr ⟨eq,hf⟩)
    have := (tau_le_card tr).trans (card_insert_le _ _)
    have := hU.2
    have := ex _ he
    omega

namespace Trial
variable (s : Trial H P A p)
include s

theorem tau_eq : tau H = tau (outer H A) + 9 := by
  have := s.st.bundle_drop s.sub (by rw [s.eq];decide) (by rw [s.three];decide)
  rwa [s.three] at this

theorem min_score : 3 ≤ amount H A := by
  have h : ∑ _a ∈ A, 1 ≤ amount H A := sum_le_sum fun _ ha => s.pos ha
  simpa [s.three] using h

theorem support : mid A ⊆ verts H := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  exact (s.val ha).support hx

theorem mid_card : (mid A).card = 21 := by
  have ds : (A : Set (Occ α)).PairwiseDisjoint Prod.snd := fun _ ha _ hb ne => s.dis ha hb ne
  rw [mid,card_biUnion ds,sum_congr rfl (show ∀ a ∈ A, a.2.card = 7 from
    fun _ h => (s.val h).seven),sum_const,smul_eq_mul,s.three]

theorem strict : outer H A ⊂ H := del_ssubset s.support
  (card_pos.mp (by rw [s.mid_card];decide))

theorem base_sub : bases A ⊆ H \ outer H A := by
  intro e he
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
  exact s.blocks_inside ha he

theorem edge_count :
    (H \ outer H A).card = 18 + (tripleArms H A).card := by
  have ds : (A : Set (Occ α)).PairwiseDisjoint Prod.fst := fun _ ha _ hb ne => s.base_dis ha hb ne
  have eq : (H \ outer H A) \ bases A = tripleArms H A := by
    ext e; simp only [tripleArms,mem_sdiff];tauto
  have add := card_sdiff_add_card_eq_card s.base_sub
  rw [eq,bases,card_biUnion ds,sum_congr rfl (show ∀ a ∈ A, a.1.card = 6 from
    fun _ h => (s.val h).six),sum_const,smul_eq_mul,s.three] at add
  omega

theorem pos_count : (positions (H \ outer H A) (verts H \ mid A)).card ≤
    3 * (tripleArms H A).card + amount H A := by
  have ds : (A : Set (Occ α)).PairwiseDisjoint Prod.snd := fun _ ha _ hb ne => s.dis ha hb ne
  have points : 54 ≤ (∑ x ∈ mid A, deg H x) + amount H A := by
    unfold mid amount total
    rw [sum_biUnion ds,← sum_add_distrib]
    have low := sum_le_sum (show ∀ a ∈ A, 18 ≤ (∑ x ∈ a.2, deg H x) + score H a.1 a.2 from
      fun _ ha => (s.val ha).sixteen s.st.ha)
    simpa [s.three] using low
  have same : ∀ x ∈ mid A, deg H x = deg (H \ outer H A) x := by
    intro x hx
    unfold deg
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun hk =>
        disjoint_left.mp (mem_filter.mp hk).2 hxe hx⟩,hxe⟩
    exact fun h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  rw [sum_congr rfl same] at points
  change 54 ≤ (∑ x ∈ mid A, deg (H \ outer H A) x) + amount H A at points
  rw [incidence_degree]
  have b := sum_sdiff (f := deg (H \ outer H A)) s.support
  rw [sum_deg_over (verts_mono (show H \ outer H A ⊆ H from sdiff_subset)),← sum_deg_card,
    sum_deg_eq (s.st.ha.mono sdiff_subset).1,s.edge_count] at b
  omega

theorem restore {Q : Finset (Occ α)} (hq : Family H H Q)
    (sep : ∀ a ∈ Q, Disjoint (mid A) a.2) : amount H Q + amount H A ≤ amount H P := by
  have ds : ∀ a ∈ A, ∀ b ∈ Q, Disjoint a.2 b.2 :=
    fun a ha b hb => (sep b hb).mono_left fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
  have dis : Disjoint Q A := by
    apply disjoint_left.mpr
    intro a hq' ha
    obtain ⟨x,hx⟩ := (s.val ha).nonempty
    exact disjoint_left.mp (ds a ha a hq') hx hx
  have both : Family H H (Q ∪ A) := by
    refine ⟨fun a ha => (mem_union.mp ha).elim (hq.1 a) (fun ha => s.val ha),?_⟩
    intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hq.2 ha hb ne
    · exact (ds b hb a ha).symm
    · exact ds a ha b hb
    exact s.dis ha hb ne
  have add : amount H (Q ∪ A) = amount H Q + amount H A := sum_union dis
  exact add.symm.le.trans (s.st.hp.2.2 _ both)
end Trial

namespace Agenda
variable (d : Agenda H P A p)
local notation "G" => outer H A

theorem fill (ht : IsTransversal d.requirements T) (ha : a ∈ A) :
    ∃ U : Finset α, U.card ≤ 3 ∧ p a ∈ U ∧ IsTransversal a.1 (T ∪ U) ∧
      ∀ e ∈ tripleArms H A, d.own e = a → (e ∩ (T ∪ U)).Nonempty := by
  by_cases h : ∃ f ∈ tripleArms H A, d.own f = a
  · obtain ⟨f,hf,rfl⟩ := h
    obtain ⟨x,hx⟩ := ht _ (mem_image_of_mem d.mark hf)
    obtain ⟨hx,hxt⟩ := mem_inter.mp hx
    have hm : Demand (d.own f) f (d.site f) (p (d.own f)) x := by
      refine ⟨fun hi => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_,d.owner hf,hi⟩),?_⟩
      exact (mem_insert.mp (mem_sdiff.mp hx).1).elim
        (fun eq => Or.inr (eq.symm ▸ (d.valid _ hf).enable)) Or.inl
    obtain ⟨U,hU,hp,tr,hit⟩ := (d.defc hf).fill_demand (d.s.atPt _ (d.owner hf)) hxt hm
    exact ⟨U,hU,hp,tr,fun _ he eq => (d.own_inj he hf eq).symm ▸ hit⟩
  obtain ⟨U,hU,hp,tr⟩ := (d.s.val ha).single (d.s.atPt _ ha)
  exact ⟨U,hU,hp,isTransversal_mono subset_union_right tr,fun e he eq => (h ⟨e,he,eq⟩).elim⟩

theorem high : tau G < tau (G ∪ d.requirements) := by
  have hn : ∀ e ∈ G ∪ d.requirements, e.Nonempty := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact d.s.st.ha.edges_nonempty e (d.s.strict.1 he)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (d.lower _ hf))
  obtain ⟨T,hT,_⟩ := exists_tauSet hn
  have tr : IsTransversal d.requirements T := fun _ h => hT.1 _ (mem_union_right _ h)
  choose! U hu using fun a (h : a ∈ A) => d.fill tr h
  let V := T ∪ A.biUnion U
  have add : ∀ a ∈ A, T ∪ U a ⊆ V := fun a ha =>
    union_subset_union (Subset.refl _) (fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩)
  have cover : IsTransversal H V := by
    intro e he
    by_cases g : e ∈ G
    · exact isTransversal_mono subset_union_left hT.1 e (mem_union_left _ g)
    by_cases b : e ∈ bases A
    · obtain ⟨a,ha,hm⟩ := mem_biUnion.mp b
      exact isTransversal_mono (add _ ha) (hu a ha).2.2.1 _ hm
    have hf : e ∈ tripleArms H A := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,b⟩,g⟩
    obtain ⟨x,hx⟩ := (hu _ (d.owner hf)).2.2.2 e hf rfl
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,add _ (d.owner hf) (mem_inter.mp hx).2⟩⟩
  by_contra! bad
  apply d.s.bad V ⟨cover,le_antisymm ?_ (tau_le_card cover)⟩
  · intro a ha; exact add _ ha (mem_union_right _ (hu _ ha).2.1)
  have bound := card_union_le T (A.biUnion U)
  have low : (A.biUnion U).card ≤ ∑ _a ∈ A, 3 := card_biUnion_le.trans
    (sum_le_sum (fun a ha => (hu a ha).1))
  rw [sum_const,smul_eq_mul,d.s.three] at low
  have := d.s.tau_eq
  have := hT.2
  unfold V
  omega

end Agenda
end JSP621.Score
