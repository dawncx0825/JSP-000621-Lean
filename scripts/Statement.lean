import JSP621
/- Independent expansion of the question in Formal Conjectures 757,
   6a74b2ec93ffb200a8b7d6182b88064d1170dcd3. See ATTRIBUTION.md. -/
open scoped Pointwise
namespace Audit757

def Original (c : ℝ) : Prop :=
  ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
    ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a + u = b + v → (a = b ∧ u = v) ∨ (a = v ∧ u = b)) ∧
      c * A.ncard ≤ (S.ncard : ℝ)

#print Original
theorem agrees : Original = Erdos757.IsAdmissible := rfl
theorem precise : Erdos757.Target ↔ (5 / 9 : ℝ) = sSup {c | Original c} := Iff.rfl

theorem remaining : (5 / 9 : ℝ) = sSup {c | Original c} ↔
    ∀ F : Finset ℝ, Erdos757EightFifteenths.Is45 (F : Set ℝ) →
      9 * E757.tau (Erdos757EightFifteenths.apEdges F) ≤ 4 * F.card :=
  JSP621.target_iff
#print axioms agrees
#print axioms precise
#print axioms remaining
end Audit757

namespace Audit757
theorem universal : Original (5/9) := JSP621.five_ninths_admissible
theorem exact_answer : (5/9 : ℝ) = sSup {c | Original c} := JSP621.erdos_757
#check @universal
#print universal
#print axioms universal
#check @exact_answer
#print exact_answer
#print axioms exact_answer
end Audit757
