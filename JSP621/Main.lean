import JSP621.Arithmetic
import JSP621.UpperBound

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
