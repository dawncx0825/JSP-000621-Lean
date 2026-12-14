module

public import JSP621.Main
public import JSP621.Induction
public import JSP621.Forbidden
public import JSP621.Midpoints
public import JSP621.Matching

@[expose] public section
namespace JSP621
open E757 PA757 Erdos757EightFifteenths

/-- The minimum-order argument uses actual AP hypergraphs throughout.
It does not assume a subfamily of APs is induced by a point set. -/
theorem minimal_real {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (bad : 4 * F.card < 9 * tau (apEdges F))
    (least : ∀ U : Finset ℝ, U ⊂ F → 9 * tau (apEdges U) ≤ 4 * U.card) :
    verts (apEdges F) = F ∧ Connected (apEdges F) := by
  have ha := apEdges_inA h
  have hv := ap_verts_subset F
  have existsBad : ∃ C ∈ comps (apEdges F), 4 * (verts C).card < 9 * tau C := by
    by_contra! hn
    have hsum := Finset.sum_le_sum hn
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← tau_eq_sum_comps ha.edges_nonempty,
      sum_card_verts_comps ha.edges_nonempty] at hsum
    have := Finset.card_le_card hv
    omega
  obtain ⟨C, hc, badC⟩ := existsBad
  have cl := isClosedIn_of_mem_comps hc
  have sub := (verts_mono cl.1).trans hv
  have eq : verts C = F := by
    apply Finset.Subset.antisymm sub
    intro x hx
    by_contra hn
    have le := least (verts C) ⟨sub, fun hb => hn (hb hx)⟩
    have hC : C ⊆ apEdges (verts C) := by
      intro e he
      obtain ⟨u,v,w,_,_,_,hu,hv',ht,rfl⟩ := mem_apEdges.mp (cl.1 he)
      exact mem_apEdges.mpr ⟨u,v,w,mem_verts_of_mem he (by simp),
        mem_verts_of_mem he (by simp),mem_verts_of_mem he (by simp),hu,hv',ht,rfl⟩
    have ht := tau_mono (fun _ he => Finset.card_pos.mp (by rw [(apEdges_spec he).2]; decide)) hC
    omega
  have eqC : apEdges F = C := by
    refine Finset.Subset.antisymm (fun e he => cl.2 e he ?_) cl.1
    obtain ⟨x,hx⟩ := ha.edges_nonempty e he
    rw [eq]
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,(apEdges_spec he).1 hx⟩
  exact ⟨by rw [eqC,eq], by rw [eqC]; exact connected_component ha hc⟩

/-- The following necessary conditions all refer to the same real input. -/
theorem counterexample_of_not_target (h : ¬ Erdos757.Target) :
    ∃ F : Finset ℝ, Is45 (F : Set ℝ) ∧ 4 * F.card < 9 * tau (apEdges F) ∧
      47 ≤ F.card ∧ 17 * F.card < 18 * (apEdges F).card ∧
      verts (apEdges F) = F ∧ Connected (apEdges F) := by
  classical
  have hex : ∃ n : ℕ, ∃ F : Finset ℝ, F.card = n ∧ Is45 (F : Set ℝ) ∧
      4 * F.card < 9 * tau (apEdges F) := by
    have := mt target_iff.mpr h
    push Not at this
    obtain ⟨F,hF,hb⟩ := this
    exact ⟨_,F,rfl,hF,hb⟩
  obtain ⟨F,hn,hF,hb⟩ := Nat.find_spec hex
  obtain ⟨hl,hd,_⟩ := obstruction hF hb
  refine ⟨F,hF,hb,hl,hd,minimal_real hF hb ?_⟩
  intro U hu
  by_contra! hbad
  have hh : Is45 (U : Set ℝ) :=
    fun B hs => hF B (hs.trans (Finset.coe_subset.mpr hu.1))
  exact Nat.find_min hex (hn ▸ Finset.card_lt_card hu) ⟨U,rfl,hh,hbad⟩

/-- Reduction to the unscored ordinary case of Liu's Proposition 4.
This is conditional. It does not prove that case. -/
theorem target_of_unscored
    (pieces : ∀ K : System ℝ, InA K → Sparse K → QFree K → CutFree K →
      (∀ e ∈ K, tau (K.erase e) + 1 = tau K) →
      (∀ k : Fin 3, ∀ g : ℕ → ℝ, Set.InjOn g ↑(Block.ends ∪ Block.interior) →
        Block.edges k g ⊆ K → 2 ≤ (Block.contacts K k g).card) →
      potential (tau K) (verts K).card K.card 0 0 0 ≤ 2) :
    (5/9 : ℝ) = sSup {c | Erdos757.IsAdmissible c} := by
  apply target_of_cover
  intro F h
  rcases (apEdges F).eq_empty_or_nonempty with he | he
  · rw [he,tau_empty]
    omega
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  have hb := strong9_of_pieces ha hs (fun K hk =>
    pieces K (ha.mono hk) (sparse_subset hs hk) ((apEdges_QFree h).mono hk)) he
  have := Finset.card_le_card (ap_verts_subset F)
  omega

end JSP621
