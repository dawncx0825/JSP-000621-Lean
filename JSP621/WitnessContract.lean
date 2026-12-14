module
public import JSP621.WitnessRank

/-! Two witnesses may end at different pairs spanning the same plane.
An optimal family for the pair union has a support meeting each witness
only at its own pair. Beyond that support, the proper-subfamily bound
still pays for every edge common to the two witnesses. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {W W' B J D K : Family α}
  {A A' P Q X H T : Finset α}

theorem Witness.cut_pair (hw : Witness W A P) (r : Witness W P A)
    (hb : W ⊆ B) (pt : P ⊆ T) (lo : rank B T < rank B (A ∪ P)) :
    support W ∩ T = P := by
  obtain ⟨I,_,U,tu,iu,ru,free⟩ := closed_extension B T
  have na : ¬ A ⊆ U := fun au =>
    lo.not_ge ((rank_mono B (union_subset au (pt.trans tu))).trans_eq ru)
  have same := (r.outside hb iu free (pt.trans tu) na).2
  refine Subset.antisymm ?_ (subset_inter (hw.terminals.trans sdiff_subset) pt)
  intro x hx
  obtain ⟨xw,xt⟩ := mem_inter.mp hx
  by_contra no
  have xu : x ∈ support W \ U := same.symm ▸ mem_sdiff.mpr ⟨xw,no⟩
  exact (mem_sdiff.mp xu).2 (tu xt)

theorem Witness.cut_disjoint (r : Witness W P A) (cut : support W ∩ T = P)
    (jt : support J ⊆ T) : Disjoint J W := by
  apply disjoint_left.mpr
  intro e ej ew
  have sub : support {e} ⊆ P := by
    rw [← cut]
    exact subset_inter (support_mono (singleton_subset_iff.mpr ew))
      ((support_mono (singleton_subset_iff.mpr ej)).trans jt)
  have := r.strict {e} (singleton_subset_iff.mpr ew) (singleton_nonempty _)
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at this
  omega

theorem Witness.cut_count (hw : Witness W A P) (cut : support W ∩ T = P)
    (eq : support W \ H = support W \ A) (np : P.card = 2) :
    (support W \ (H ∪ T)).card + 1 = W.card := by
  have e : (support W \ H) ∩ T = P := by
    rw [eq]
    exact Subset.antisymm ((inter_subset_inter sdiff_subset (Subset.refl _)).trans_eq cut)
      (subset_inter hw.terminals (cut ▸ inter_subset_right))
  have h := card_sdiff_add_card_inter (support W \ H) T
  rw [e,np,sdiff_sdiff_left] at h
  have := congrArg card eq
  have := hw.count
  omega

theorem Witness.cut_overlap (hw : Witness W A P) (cut : support W ∩ T = P)
    (eq : support W \ H = support W \ A) (np : P.card = 2)
    (kw : K ⊆ W) (ne : K ≠ W) : K.card ≤ (support K \ (H ∪ T)).card := by
  have sub : (support K \ A) ∪ P ⊆ (support K \ (H ∪ T)) ∪ P := by
    apply union_subset _ subset_union_right
    intro x hx
    obtain ⟨xk,na⟩ := mem_sdiff.mp hx
    have xw := support_mono kw xk
    by_cases xt : x ∈ T
    · exact mem_union_right _ (cut ▸ mem_inter.mpr ⟨xw,xt⟩)
    have nh : x ∉ H := (mem_sdiff.mp (show x ∈ support W \ H from
      eq.symm ▸ mem_sdiff.mpr ⟨xw,na⟩)).2
    exact mem_union_left _ (mem_sdiff.mpr ⟨xk,fun h => (mem_union.mp h).elim nh xt⟩)
  have := (hw.proper _ kw ne).trans ((card_le_card sub).trans (card_union_le _ _))
  omega

theorem cut_budget (np : P.card = 2) (rp : rank B P = 2)
    (jb : J ⊆ B) (jt : support J ⊆ T) (dh : support D ⊆ H)
    (nt : T.card ≤ J.card + 2) : (T \ H).card ≤ (J \ D).card + 2 := by
  have le := rank_le (show J ∩ D ⊆ B from inter_subset_left.trans jb) P
  have := card_union_le (support (J ∩ D)) P
  have := card_le_card (show support (J ∩ D) ⊆ T ∩ H from
    subset_inter ((support_mono inter_subset_left).trans jt)
      ((support_mono inter_subset_right).trans dh))
  have := card_sdiff_add_card_inter T H
  have := card_sdiff_add_card_inter J D
  unfold weight at le
  omega

private theorem contraction_count (hw : Witness W A P) (hw' : Witness W' A' Q)
    (cp : support W ∩ T = P) (cq : support W' ∩ T = Q)
    (ep : support W \ H = support W \ A) (eq : support W' \ H = support W' \ A')
    (np : P.card = 2) (nq : Q.card = 2) (hne : P ≠ Q)
    (jt : support J ⊆ T) (sep : Disjoint J (W ∪ W')) (jt' : (T \ H).card ≤ J.card + 2) :
    (support (J ∪ (W ∪ W')) \ H).card ≤ (J ∪ (W ∪ W')).card := by
  have ne : W ≠ W' := by rintro rfl;exact hne (cp.symm.trans cq)
  have overlap : (W ∩ W').card ≤ (support (W ∩ W') \ (H ∪ T)).card := by
    by_cases ok : W ∩ W' = W
    · exact hw'.cut_overlap cq eq nq inter_subset_right (fun h => ne (ok.symm.trans h))
    exact hw.cut_overlap cp ep np inter_subset_left ok
  let U := support W \ (H ∪ T)
  let V := support W' \ (H ∪ T)
  have ov : (W ∩ W').card ≤ (U ∩ V).card := overlap.trans (card_le_card (subset_inter
    (sdiff_subset_sdiff (support_mono inter_subset_left) (Subset.refl _))
    (sdiff_subset_sdiff (support_mono inter_subset_right) (Subset.refl _))))
  have sub : support (J ∪ (W ∪ W')) \ H ⊆ T \ H ∪ (U ∪ V) := by
    intro x hx
    obtain ⟨hx,xh⟩ := mem_sdiff.mp hx
    by_cases xt : x ∈ T
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xt,xh⟩)
    have no : x ∉ H ∪ T := fun h => (mem_union.mp h).elim xh xt
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    rcases mem_union.mp he with ej|ew
    · exact (xt (jt (mem_biUnion.mpr ⟨e,ej,xe⟩))).elim
    exact mem_union_right _ (mem_union.mpr ((mem_union.mp ew).imp
      (fun h => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,h,xe⟩,no⟩)
      (fun h => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,h,xe⟩,no⟩)))
  have est := (card_le_card sub).trans (card_union_le _ _)
  have p : U.card + 1 = W.card := hw.cut_count cp ep np
  have q : V.card + 1 = W'.card := hw'.cut_count cq eq nq
  have := card_union_add_card_inter U V
  have := card_union_add_card_inter W W'
  rw [card_union_of_disjoint sep]
  omega

theorem contracted_witness_rank (hw : Witness W A P) (rw : Witness W P A)
    (hw' : Witness W' A' Q) (rw' : Witness W' Q A') (hb : W ⊆ B) (hb' : W' ⊆ B)
    (hne : P ≠ Q) (ha : A ⊆ X) (ha' : A' ⊆ X) (np : P.card = 2) (nq : Q.card = 2)
    (rp : rank B P = 2) (rq : rank B Q = 2) (rpq : rank B (P ∪ Q) = 2)
    (ap : rank B (A ∪ P) = 3) (aq : rank B (A' ∪ Q) = 3) :
    rank B (X ∪ P ∪ Q) = rank B X := by
  rw [union_assoc]
  refine le_antisymm ?_ (rank_mono B subset_union_left)
  obtain ⟨D,_,H,xh,dh,rh,free⟩ := closed_extension B X
  by_contra! bad
  have low : rank B (H ∩ (P ∪ Q)) < 2 := by
    have le := rank_submod B H (P ∪ Q)
    have hi := rank_mono B (union_subset_union xh (Subset.refl (P ∪ Q)))
    omega
  have ph : ¬ P ⊆ H := fun sub =>
    (show ¬rank B P < 2 by omega) ((rank_mono B (subset_inter sub subset_union_left)).trans_lt low)
  have qh : ¬ Q ⊆ H := fun sub =>
    (show ¬rank B Q < 2 by omega) ((rank_mono B (subset_inter sub subset_union_right)).trans_lt low)
  obtain ⟨pd,ep⟩ := hw.outside hb dh free (ha.trans xh) ph
  obtain ⟨qd,eq⟩ := hw'.outside hb' dh free (ha'.trans xh) qh
  obtain ⟨J,jb,min⟩ := rank_attained B (P ∪ Q)
  let T := support J ∪ (P ∪ Q)
  have jt : support J ⊆ T := subset_union_left
  have nt : T.card ≤ J.card + 2 := by unfold T;unfold weight at min;omega
  have rT : rank B T ≤ 2 := by
    have le := rank_le jb T
    rw [weight,union_eq_right.mpr jt] at le
    omega
  have cp := hw.cut_pair rw hb (show P ⊆ T from subset_union_left.trans subset_union_right) (by omega)
  have cq := hw'.cut_pair rw' hb' (show Q ⊆ T from subset_union_right.trans subset_union_right) (by omega)
  have sj := cut_budget np rp jb jt dh nt
  have jd : support (J \ D) ⊆ T := (support_mono sdiff_subset).trans jt
  have sep := disjoint_union_right.mpr ⟨rw.cut_disjoint cp jd,rw'.cut_disjoint cq jd⟩
  have cnt := contraction_count hw hw' cp cq ep eq np nq hne jd sep sj
  have ne : (J \ D ∪ (W ∪ W')).Nonempty := by
    have pos := hw.cut_count cp ep np
    have wn := card_pos.mp (show 0 < W.card by omega)
    exact wn.mono (subset_union_left.trans subset_union_right)
  exact cnt.not_gt (free _ (union_subset (sdiff_subset.trans jb) (union_subset hb hb'))
    (disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,disjoint_union_right.mpr ⟨pd,qd⟩⟩) ne)
end JSP621.Exterior
