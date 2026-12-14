import Order
import JSP621.Midpoints

namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset

/-- Near the threshold, a violation must be a full-support, saturated
AP system. 65 with just 62 triples would have slack zero. -/
theorem near {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : F.card ≤ 68)
    (bad : 4 * F.card < 9 * tau (apEdges F)) :
    ((F.card = 56 ∧ tau (apEdges F) = 25) ∨ (F.card = 65 ∧ tau (apEdges F) = 29)) ∧
    verts (apEdges F) = F ∧ (apEdges F).card + 2 = F.card ∧ Connected (apEdges F) ∧
    (∀ hne : F.Nonempty, ∀ x ∈ F, F.min' hne < x → x < F.max' hne →
        ∃! e, e ∈ apEdges F ∧ mid e = x) := by
  have a := ap_admissible h
  have hi := sparse_inequality a.ha a.hs
  have hv := card_le_card (ap_verts_subset F)
  obtain ⟨h47, hd, _, hm⟩ := obstruction h bad
  have hc := card_add_two_ncomp_le a.ha.1.card3 a.hs
  have hc' := one_le_ncomp a.ha.edges_nonempty (card_pos.mp (by omega))
  have lo : F.card = 56 ∨ 65 ≤ F.card := by
    by_contra! neg
    exact (not_le.mpr bad) ((cover_iff h).mpr (through64_except56 h (by omega) neg.1))
  have h67 : F.card ≠ 67 := by
    intro eq
    obtain ⟨S,hs,c,sid⟩ := sidon38 F h eq
    exact (not_le.mpr bad) ((cover_iff h).mpr ⟨S,hs,sid,by omega⟩)
  have cases : (F.card = 56 ∧ tau (apEdges F) = 25) ∨
      (F.card = 65 ∧ tau (apEdges F) = 29) := by
    have hlow : 25 ≤ tau (apEdges F) := by omega
    have hhigh : tau (apEdges F) ≤ 30 := by omega
    interval_cases ht : tau (apEdges F) <;> omega
  have con := connected_of_ncomp a.ha (by omega)
  have full : (apEdges F).card + 2 = F.card := by
    by_contra neq
    have tight : slack (apEdges F) = 0 := by unfold slack; omega
    have tr := tight_through Tables.psi_checked Tables.no21_checked Tables.small_checked 67 le_rfl
    have rows := (tr _ a con tight (by omega)).1
    unfold Num.tightRows at rows
    omega
  exact ⟨cases,eq_of_subset_of_card_le (ap_verts_subset F) (by omega),full,con,
    fun ne _ hx => midpoint_saturation h ne full hx⟩

theorem at56 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : F.card = 56)
    (bad : 4 * F.card < 9 * tau (apEdges F)) :
    (∃ x ∈ F, deg (apEdges F) x = 4) ∨
      ((∀ x ∈ F, deg (apEdges F) x = 2 ∨ deg (apEdges F) x = 3) ∧
       (F.filter (fun x => deg (apEdges F) x = 2)).card = 6) := by
  obtain ⟨hc,hv,hm,c,_⟩ := near h (by omega) bad
  have a := ap_admissible h
  have ht : tau (apEdges F) = 25 := by omega
  have sl : slack (apEdges F) ≤ 1 := by unfold slack; rw [hv]; omega
  by_cases d : Subcubic (apEdges F)
  · right
    have cf := cut_free a.ha a.hs sl c
    have lf := (Tables.psi_checked _ a.ha d
      (noncubic_of_sparse a.ha a.hs c.1) cf (by omega)).2
    unfold Num.leafBound Num.lowOrder Num.z at lf
    rw [hv] at lf
    have all : ∀ x ∈ F, deg (apEdges F) x = 2 ∨ deg (apEdges F) x = 3 := by
      intro x hx
      have hx' : x ∈ verts (apEdges F) := by rwa [hv]
      have pos := one_le_deg hx'
      have hi := d x
      by_contra! neg
      have l : x ∈ leaves (apEdges F) := mem_filter.mpr ⟨hx', by omega⟩
      have := card_pos.mpr (show (leaves (apEdges F)).Nonempty from ⟨_,l⟩)
      omega
    refine ⟨all,?_⟩
    have eq : ∑ x ∈ F, (deg (apEdges F) x + if deg (apEdges F) x = 2 then 1 else 0) =
        ∑ _x ∈ F, (3 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      rcases all x hx with h2 | h3 <;> simp [*]
    have sd := sum_deg_eq a.ha.1
    rw [hv] at sd
    rw [sum_add_distrib,sd,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at eq
    omega
  obtain ⟨x,hx⟩ := high_of_not_subcubic a sl d
  left
  exact ⟨x,hv ▸ mem_verts_of_deg_pos (H := apEdges F) (u := x) (by omega),hx⟩

#print axioms near
#print axioms at56
end JSP621
