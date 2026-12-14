module
public import JSP621.Rank

/-! Equation (13.1) without a choice of field. Closing a pair
cannot capture any other witness point at joint rank three. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {W B : Family α} {A P X : Finset α}

namespace Witness

theorem upper (d : Witness W A P) (hb : W ⊆ B) (ha : A.card = 2)
    (sub : X ⊆ support W) : rank B X ≤ 3 := by
  have c := d.count
  have n := card_sdiff_add_card_inter (support W) A
  have u := card_le_card (show support W ∩ A ⊆ A from inter_subset_right)
  have r := rank_le hb X
  rw [weight,union_eq_left.mpr sub] at r
  omega

theorem joint_upper (d : Witness W A P) (r : Witness W P A) (hb : W ⊆ B)
    (ha : A.card = 2) : rank B (A ∪ P) ≤ 3 :=
  d.upper hb ha (union_subset (r.terminals.trans sdiff_subset) (d.terminals.trans sdiff_subset))

theorem extra (d : Witness W A P) (hb : W ⊆ B) (sub : X ⊆ support W)
    (ax : A ⊆ X) (more : A.card < X.card) : rank B (A ∪ P) ≤ rank B X := by
  obtain ⟨J,_,H,hx,hj,hr,hf⟩ := closed_extension B X
  have ah := ax.trans hx
  suffices ph : P ⊆ H by exact (rank_mono B (union_subset ah ph)).trans_eq hr
  by_contra hp
  have same := (d.outside hb hj hf ah hp).2
  have xa : X ⊆ A := by
    intro x xm
    by_contra no
    have out : x ∈ support W \ H := same.symm ▸ mem_sdiff.mpr ⟨sub xm,no⟩
    exact (mem_sdiff.mp out).2 (hx xm)
  exact more.not_ge (card_le_card xa)

theorem triple (d : Witness W A P) (r : Witness W P A) (hb : W ⊆ B)
    (ha : A.card = 2) (hp : P.card = 2) (sub : X ⊆ A ∪ P) (len : X.card = 3) :
    rank B X = rank B (A ∪ P) := by
  have whole := sub.trans (union_subset (r.terminals.trans sdiff_subset)
    (d.terminals.trans sdiff_subset))
  refine le_antisymm (rank_mono B sub) ?_
  by_cases ax : A ⊆ X
  · exact d.extra hb whole ax (by omega)
  have px : P ⊆ X := by
    by_contra bad
    have ca := card_lt_card (show X ∩ A ⊂ A from
      ⟨inter_subset_right,fun rev => ax (rev.trans inter_subset_left)⟩)
    have cp := card_lt_card (show X ∩ P ⊂ P from
      ⟨inter_subset_right,fun rev => bad (rev.trans inter_subset_left)⟩)
    have size := card_union_le (X ∩ A) (X ∩ P)
    rw [← inter_union_distrib_left,inter_eq_left.mpr sub] at size
    omega
  rw [union_comm]
  exact r.extra hb whole px (by omega)

end Witness
end JSP621.Exterior
