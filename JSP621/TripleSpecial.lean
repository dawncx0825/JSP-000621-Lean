module
public import JSP621.TripleData

/-! At any vertex of a component, surviving marks pay for restored
incidences in the original system. Summing on disjoint interiors
gives a transfer bound for the entire ordinary packing. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G L C : System α} {Q : Finset (Occ α)} {T : Finset α}

theorem family_up (gh : G ⊆ H) (hQ : Family G C Q) : Family H C Q :=
  ⟨fun _ ha => ⟨(hQ.1 _ ha).1.trans gh,(hQ.1 _ ha).2⟩,hQ.2⟩

private theorem toll_points (gh : G ⊆ H) (hc : C ∈ comps L) {V : Finset α}
    (vc : V ⊆ verts C) :
    (positions (H \ (C ∩ G)) V).card ≤ (positions (C \ (C ∩ G)) V).card +
      ∑ p ∈ V, (deg (H \ G) p - deg (L \ G) p + deg (G \ L) p) := by
  rw [positions_add gh inter_subset_right,incidence_degree,incidence_degree,
    incidence_degree,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have inC : ∀ e ∈ L, x ∈ e → e ∈ C := fun _ he xe =>
    (isClosedIn_of_mem_comps hc).2 _ he (not_disjoint_iff.mpr ⟨x,xe,vc hx⟩)
  have mark : deg (L \ G) x ≤ deg (C \ (C ∩ G)) x := by
    apply card_le_card
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨el,ng⟩ := mem_sdiff.mp he
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inC _ el xe,fun h => ng (mem_inter.mp h).2⟩,xe⟩
  have restored : deg (G \ (C ∩ G)) x ≤ deg (G \ L) x := by
    apply card_le_card
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨eg,ng⟩ := mem_sdiff.mp he
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨eg,fun el =>
      ng (mem_inter.mpr ⟨inC _ el xe,eg⟩)⟩,xe⟩
  omega

theorem toll_transfer (gh : G ⊆ H) (hc : C ∈ comps L) (hQ : Family G C Q) :
    amount C Q ≤ amount H Q + toll H G L C := by
  let w := fun p => deg (H \ G) p - deg (L \ G) p + deg (G \ L) p
  have step : ∀ a ∈ Q, score C a.1 a.2 ≤ score H a.1 a.2 + ∑ x ∈ a.2, w x := by
    intro a ha
    have v := hQ.1 a ha
    have common : a.1 ⊆ C ∩ G := subset_inter v.2.1 v.1
    have := toll_points gh hc v.support
    unfold score w
    rw [positions_add (show C ∩ G ⊆ C from inter_subset_left) common,
      positions_add (show C ∩ G ⊆ H from inter_subset_right.trans gh) common]
    omega
  have vs : Q.biUnion Prod.snd ⊆ verts C := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact (hQ.1 _ ha).support hx
  have sum := sum_le_sum step
  rw [sum_add_distrib,← sum_biUnion hQ.2] at sum
  exact sum.trans (Nat.add_le_add_left (sum_le_sum_of_subset (f := w) vs) _)

theorem toll_simple (gh : G ⊆ H) (hc : C ∈ comps L)
    (one : C \ G = {T}) (_len : T.card = 3)
    (limit : 2 ≤ (positions (H \ (C ∩ G)) (verts C)).card - T.card) :
    2 ≤ toll H G L C := by
  have eq : C \ (C ∩ G) = C \ G := by ext; simp
  have b := toll_points gh hc (Subset.refl _)
  rw [eq,one] at b
  have small : (positions {T} (verts C)).card ≤ T.card := by
    rw [positions,card_sigma,sum_singleton]
    exact card_le_card inter_subset_left
  unfold toll
  omega

end JSP621.Score
