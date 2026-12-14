module

public import JSP621.Arithmetic
public import JSP621.UpperBound

@[expose] public section

open E757 Erdos757EightFifteenths
namespace JSP621

theorem bounds : (6/11 : ℝ) ≤ sSup {c | Erdos757.IsAdmissible c} ∧
    sSup {c | Erdos757.IsAdmissible c} ≤ (5/9 : ℝ) :=
  ⟨PA757.six_elevenths_le_sSup, upper⟩

/-- A conditional reduction, not the final theorem. -/
theorem target_of_cover
    (h : ∀ F : Finset ℝ, Is45 (F : Set ℝ) → 9 * tau (apEdges F) ≤ 4 * F.card) :
    (5 / 9 : ℝ) = sSup {c | Erdos757.IsAdmissible c} :=
  le_antisymm (le_csSup ⟨1, fun _ hc => admissible_le_one hc⟩
    (admissible_iff.mpr h)) upper

end JSP621

namespace JSP621
open PA757

/-- An optimum of this problem is necessarily attained, even though
the problem is phrased as a supremum over real constants. -/
theorem optimum_attained :
    Erdos757.IsAdmissible (sSup {c | Erdos757.IsAdmissible c}) := by
  intro A ha h
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨_, ha.coe_toFinset⟩
  obtain ⟨S, hs, hsid, he⟩ := sidon_complement (F := F) h
  refine ⟨S, Finset.coe_subset.mpr hs, hsid, ?_⟩
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
  rcases F.eq_empty_or_nonempty with hf | hf
  · simp [hf]
  have hp : (0 : ℝ) < F.card := by exact_mod_cast hf.card_pos
  apply (le_div_iff₀ hp).mp
  apply csSup_le (show {c | Erdos757.IsAdmissible c}.Nonempty from
    ⟨6/11, six_elevenths_admissible⟩)
  intro c hc
  obtain ⟨T, ht, hT, hk⟩ := (show Erdos757.IsAdmissible c from hc) F.finite_toSet h
  have fin := F.finite_toSet.subset ht
  obtain ⟨U, rfl⟩ : ∃ U : Finset ℝ, (U : Set ℝ) = T := ⟨_, fin.coe_toFinset⟩
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hk
  have := sidon_complement_bound (Finset.coe_subset.mp ht) hT
  exact (le_div_iff₀ hp).mpr (hk.trans (by exact_mod_cast (show U.card ≤ S.card by omega)))

theorem target_iff : Erdos757.Target ↔
    ∀ F : Finset ℝ, Is45 (F : Set ℝ) → 9 * tau (apEdges F) ≤ 4 * F.card := by
  refine ⟨fun he => admissible_iff.mp ?_, target_of_cover⟩
  change (5/9 : ℝ) = sSup {c | Erdos757.IsAdmissible c} at he
  rw [he]
  exact optimum_attained
end JSP621
