import Final67
import JSP621.Arithmetic

/- Optional extension with Pan Arabica Systems' separate order-67 project.
This file contains no cases of the order-67 proof. The specific use of its
tight-system classification for the weak 5/9 question is local. -/
namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths

theorem through64_except56 {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (hn : F.card ≤ 64) (skip : F.card ≠ 56) :
    ∃ S : Finset ℝ, S ⊆ F ∧ _root_.IsSidon (S : Set ℝ) ∧ 5 * F.card ≤ 9 * S.card := by
  apply (cover_iff h).mp
  by_contra! bad
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  have hi := sparse_inequality ha hs
  have hv := Finset.card_le_card (ap_verts_subset F)
  obtain ⟨h47, hd, _, hm⟩ := obstruction h bad
  have hc := card_add_two_ncomp_le ha.1.card3 hs
  have hc' := one_le_ncomp ha.edges_nonempty (Finset.card_pos.mp (by omega))
  have nt : F.card = 47 ∨ F.card = 58 := by
    have hgap : 11 * tau (apEdges F) + 4 ≤ 5 * F.card := by omega
    have hlow : 21 ≤ tau (apEdges F) := by omega
    have hhigh : tau (apEdges F) ≤ 28 := by omega
    interval_cases ht : tau (apEdges F) <;> omega
  have tight : slack (apEdges F) = 0 := by
    unfold slack
    rcases nt with _ | _ <;> omega
  have conn : Connected (apEdges F) := connected_of_ncomp ha (by rcases nt with _|_ <;> omega)
  have tr := tight_through Tables.psi_checked Tables.no21_checked Tables.small_checked 67 le_rfl
  have rows := (tr _ (ap_admissible h) conn tight (by omega)).1
  unfold Num.tightRows at rows
  omega

theorem through55 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : F.card ≤ 55) :
    ∃ S : Finset ℝ, S ⊆ F ∧ _root_.IsSidon (S : Set ℝ) ∧ 5 * F.card ≤ 9 * S.card :=
  through64_except56 h (by omega) (by omega)
#print axioms through64_except56
#print axioms through55
end JSP621
