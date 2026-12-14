module

public import Formal757
public import JSP621.Definitions

@[expose] public section

open E757 PA757 Erdos757EightFifteenths
namespace JSP621

theorem definitions_agree :
    Erdos757.IsAdmissible = Erdos757EightFifteenths.IsAdmissible := rfl

/-- Pointwise equivalence, including the empty input. -/
theorem cover_iff {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    9 * tau (apEdges F) ≤ 4 * F.card ↔
    ∃ S : Finset ℝ, S ⊆ F ∧ _root_.IsSidon (S : Set ℝ) ∧ 5 * F.card ≤ 9 * S.card := by
  constructor
  · intro ht
    obtain ⟨S, hs, hsid, he⟩ := sidon_complement h
    exact ⟨S, hs, hsid, by omega⟩
  · rintro ⟨S, hs, hsid, hk⟩
    have := sidon_complement_bound hs hsid
    omega

theorem admissible_iff :
    Erdos757.IsAdmissible (5/9) ↔
    ∀ F : Finset ℝ, Is45 (F : Set ℝ) → 9 * tau (apEdges F) ≤ 4 * F.card := by
  constructor
  · intro ha F h
    obtain ⟨S, hs, hsid, hk⟩ := ha F.finite_toSet h
    have hfin := F.finite_toSet.subset hs
    obtain ⟨T, rfl⟩ : ∃ T : Finset ℝ, (T : Set ℝ) = S := ⟨_, hfin.coe_toFinset⟩
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hk
    have hreal : (5 : ℝ) * F.card ≤ 9 * T.card := by linarith
    exact (cover_iff h).mpr ⟨T, Finset.coe_subset.mp hs, hsid, by exact_mod_cast hreal⟩
  · intro ht A ha h
    obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨_, ha.coe_toFinset⟩
    obtain ⟨S, hs, hsid, hk⟩ := (cover_iff (F := F) h).mp (ht F h)
    refine ⟨S, Finset.coe_subset.mpr hs, hsid, ?_⟩
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hreal : (5 : ℝ) * F.card ≤ 9 * S.card := by exact_mod_cast hk
    linarith

/-- A quantitative obstruction. The three terms measure excess, missing
    midpoints, and isolated vertices. No minimality assumption is needed. -/
theorem obstruction {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (bad : 4 * F.card < 9 * tau (apEdges F)) :
    47 ≤ F.card ∧ 17 * F.card < 18 * (apEdges F).card ∧
    11 * (9 * tau (apEdges F) - 4 * F.card) +
    18 * (F.card - (apEdges F).card) +
    27 * (F.card - (verts (apEdges F)).card) ≤ F.card ∧
    (apEdges F).card + 2 ≤ (verts (apEdges F)).card := by
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  have hi := sparse_inequality ha hs
  have hv := Finset.card_le_card (ap_verts_subset F)
  have ne : (apEdges F).Nonempty := by
    rcases (apEdges F).eq_empty_or_nonempty with he|hp
    · rw [he, tau_empty] at bad
      omega
    exact hp
  have hm := card_add_two_le h (Finset.Subset.refl _) ne
  exact ⟨by omega, by omega, by omega, hm⟩

theorem small {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : F.card ≤ 46) :
    ∃ S : Finset ℝ, S ⊆ F ∧ _root_.IsSidon (S : Set ℝ) ∧ 5 * F.card ≤ 9 * S.card := by
  apply (cover_iff h).mp
  by_contra! bad
  have := (obstruction h bad).1
  omega

theorem at47 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : F.card = 47)
    (bad : 4 * F.card < 9 * tau (apEdges F)) :
    tau (apEdges F) = 21 ∧ (apEdges F).card = 45 ∧ verts (apEdges F) = F ∧
    Connected (apEdges F) ∧
    (∀ x ∈ F, deg (apEdges F) x ≤ 4 ∧ tau (del (apEdges F) {x}) = 20) ∧
    (∀ K : System ℝ, K ⊂ apEdges F → tau K ≤ 20) := by
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  have hi := sparse_inequality ha hs
  have hv := Finset.card_le_card (ap_verts_subset F)
  obtain ⟨_, hd, _, hm⟩ := obstruction h bad
  have hvF := Finset.eq_of_subset_of_card_le (ap_verts_subset F) (by omega)
  have hc := card_add_two_ncomp_le ha.1.card3 hs
  have hc' := one_le_ncomp ha.edges_nonempty (Finset.card_pos.mp (by omega))
  refine ⟨by omega, by omega, hvF, connected_of_ncomp ha (by omega), ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ verts (apEdges F) := by rwa [hvF]
    have hvd := card_verts_del hx'
    have hed := card_eq_card_del_add_deg (apEdges F) x
    have ht := tau_le_tau_del_add_one ha.edges_nonempty x
    have hsub := del_subset (apEdges F) {x}
    have hi' := sparse_inequality (ha.mono hsub) (sparse_subset hs hsub)
    have hpos := one_le_deg hx'
    constructor <;> omega
  · intro K hK
    have hlt := Finset.card_lt_card hK
    have hi' := sparse_inequality (ha.mono hK.1) (sparse_subset hs hK.1)
    have hv' := Finset.card_le_card (verts_mono hK.1)
    omega

end JSP621
