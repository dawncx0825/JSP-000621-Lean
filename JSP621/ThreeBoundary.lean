module
public import JSP621.FourLinks

/-!
Finite descent for the equality obstruction. There is no assumption of
criticality after an intact deletion: if a four-link configuration uses
a noncritical intact exterior, this gives a strictly smaller obstruction.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a : Occ α} {P Q : Finset (Occ α)}

/-- The remaining three-link configuration of §4.1. -/
structure ThreeBoundary (H K : System α) (a : Occ α)
    (P Q : Finset (Occ α)) (D : Occ α → Finset (Position α)) : Prop where
  st : Step H H P
  eq : gap H P = 2
  pairs : PairOK H
  valid : Valid H H a
  pos : 0 < score H a.1 a.2
  sub : K ⊆ del H a.2
  cr : Critical K
  cost : tau K = tau (del H a.2)
  cut : TightCut H K a P
  three : (links H K).card = 3
  chosen : Maximizing H K Q
  eqK : gap K Q = 1
  defpairs : DefectivePairs K Q Prod.fst Prod.snd
  separate : (Q : Set (Occ α)).PairwiseDisjoint D
  pay : ∀ b ∈ Q, D b ⊆ positions (H \ K) b.2 ∧ (D b).card ≤ score K b.1 b.2
  paid : Q.biUnion D = incidences H K

def HasThreeBoundary (H : System α) : Prop :=
  ∃ B ⊆ H, ∃ K a P Q D, ThreeBoundary B K a P Q D

theorem Step.descend (st : Step H H P) (pairs : PairOK H) (pz : PairsZero H)
    (eq : gap H P = 2) (ha : Valid H H a) (pos : 0 < score H a.1 a.2)
    (bad : score H a.1 a.2 = 2 → ¬ Critical (del H a.2)) :
    HasThreeBoundary H := by
  induction H using Finset.strongInductionOn generalizing P a with
  | _ H rec =>
    obtain ⟨K,hk,tk,ck⟩ := reduce_critical (st.ha.mono (del_subset H a.2)).edges_nonempty
    have cut := st.scored_cut pairs eq ha pos hk ck tk
    have low : 3 ≤ (links H K).card := by
      by_cases hs : score H a.1 a.2 = 1
      · obtain ⟨f,u,d⟩ := ha.defect hs
        have hq := (cut.defect_counts d hk).1
        omega
      have sm : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
      have hstrict : K ⊂ del H a.2 :=
        ⟨hk,fun h => bad (by omega) ((Subset.antisymm hk h) ▸ ck)⟩
      have het := card_lt_card hstrict
      have hbase : a.1 ⊆ H \ del H a.2 := by
        intro e he
        refine mem_sdiff.mpr ⟨ha.2.1 he,fun h => ?_⟩
        have := ha.two_inside he
        rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp h).2,card_empty] at this
        omega
      have := card_le_card hbase
      have := ha.six
      have := card_sdiff_add_card_eq_card (del_subset H a.2)
      have := card_sdiff_add_card_eq_card cut.strict.1
      have := cut.links_eq
      omega
    obtain ⟨Q,hq,hpair⟩ := pairs K cut.strict ck cut.co
    obtain ⟨D,hd,hD,hs,hu⟩ := cut.charged hq
    have := cut.bound
    by_cases h3 : (links H K).card = 3
    · have he := cut.three_links st pairs ck hq h3 pos
      exact ⟨H,Subset.refl _,K,a,P,Q,D,st,eq,pairs,ha,pos,hk,ck,tk,cut,h3,hq,he,hpair he,
        hd,hD,Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))⟩
    have h4 : (links H K).card = 4 := by omega
    have fail : ¬ ∀ d ∈ Q, Critical (del K d.2) := cut.four_links st pairs pz ck hq h4
    push Not at fail
    obtain ⟨d,hD,nd⟩ := fail
    have := (cut.accounting Q hq).1
    have he : gap K Q = 2 := by omega
    have sd := (st.ih K cut.strict ck cut.co Q hq).2 he d hD
    have st' := st.restrict_step cut.strict ck cut.co hq
    obtain ⟨B,hb,wit⟩ := rec K cut.strict st' (pairs.sub cut.strict.1) (pz.sub cut.strict.1)
      he (st'.hp.1.1 _ hD) (by omega) (fun _ => nd)
    exact ⟨B,hb.trans cut.strict.1,wit⟩

theorem FirstQ.positive_boundary (h : FirstQ H) (pairs : PairOK H) (pz : PairsZero H)
    (notblank : ¬ Blank H) : HasThreeBoundary H := by
  rcases h.cases with hh|⟨P,hp,he,a,ha,sa⟩
  · exact (notblank hh.1).elim
  have hn := h.cl.1.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.cl.1.1.card3 _ he).le
  have hu : gap H P ≤ 2 :=
    scored_two unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih pairs hp ⟨a,ha⟩
  exact (h.step hp).descend pairs pz (by omega) (hp.1.1 _ ha) (by omega) (by omega)

end JSP621.Score
