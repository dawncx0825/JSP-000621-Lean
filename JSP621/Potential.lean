module

public import Mathlib

/-!
Arithmetic of Sections 2, 5 and 6 of Peilin Liu, *Five ninths for Sidon subsets
of (4,5)-sets*, v1. All charges here are integers. The hypotheses on score
transfer, prescriptions, positions and slots are explicit: these are bookkeeping
lemmas and do not assume or assert that the required geometric data exist.
-/

@[expose] public section

namespace JSP621

/-- The weighted potential. All edges, including pairs and singletons, count in m.
The final three arguments are numbers of pairs, marked triples and singletons. -/
def potential (t n m pairs marks singles : ℤ) : ℤ :=
  9 * t - 2 * n - 2 * m - 2 * pairs - marks - 3 * singles

/-- The score of a packing of intact and defective blocks. -/
def packingScore (r s : ℤ) : ℤ := 2 * r + s

def excess (P L : ℤ) : ℤ := 2 * P - L

theorem unscored_bound {t n m : ℤ} (hm : m + 2 ≤ n)
    (hp : potential t n m 0 0 0 ≤ 2) : 9 * t + 2 ≤ 4 * n := by
  unfold potential at hp
  omega

namespace Accounting

variable {ι : Type*}

/-- Sum the local capacity inequalities of Lemma 5. -/
theorem sum_charge (B : Finset ι) (P L c i d : ι → ℤ)
    (h : ∀ x ∈ B, 1 ≤ c x - excess (P x) (L x) + i x - d x) :
    2 * (∑ x ∈ B, P x) + (B.card : ℤ) ≤
      (∑ x ∈ B, (L x - d x)) + (∑ x ∈ B, c x) + (∑ x ∈ B, i x) := by
  have hsum := Finset.sum_le_sum (s := B) (f := fun x => 2 * P x + 1)
    (g := fun x => L x - d x + c x + i x) (by
      intro x hx
      have hx' := h x hx
      unfold excess at hx'
      omega)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one] using hsum

/-- Equation (2.3) in the nonempty case. Optional extra slack w counts
the extra cost of redundant nonordinary edges in doubled units. -/
theorem deletion {P R L q i a j z w Psum kept slots contacts pieces : ℤ}
    (hp : 2 * R + 4 * j + 4 * z + w ≤ 2 * Psum)
    (hL : kept ≤ L - a) (hi : contacts ≤ i + 3 * j)
    (hc : slots ≤ q + j - 1)
    (hcap : 2 * Psum + pieces ≤ kept + slots + contacts) :
    excess P L ≤ q + i - a - 2 * (R - P) - (1 + pieces + 4 * z + w) := by
  unfold excess
  omega

/-- With no piece, there is no strict slot inequality. -/
theorem deletion_empty {P R L a j z w : ℤ}
    (hp : 2 * R + 4 * j + 4 * z + w ≤ 0) (hL : a ≤ L) :
    excess P L ≤ -a - 2 * (R - P) - (4 * j + 4 * z + w) := by
  unfold excess
  omega

/-- Equation (2.4). The old and special parts have separate total losses.
No use of strict matching for a newly inserted edge is hidden here. -/
theorem replacement {P M L w z a ordinaryP specialP ordinaryL specialL
    ordinaryLoss specialLoss ordinaryI specialI I slots pieces : ℤ}
    (hp : 2 * M + 2 * w + 4 * z = 2 * ordinaryP + 2 * specialP)
    (hL : ordinaryL - ordinaryLoss + (specialL - specialI - specialLoss) ≤ L - a)
    (hi : ordinaryI + specialI ≤ I)
    (hcap : 2 * ordinaryP + pieces ≤ ordinaryL - ordinaryLoss + slots + ordinaryI) :
    excess P L + 2 * (M - P) + 2 * w + 4 * z + a ≤
      I + (excess specialP specialL + specialLoss) + (slots - pieces) := by
  unfold excess
  omega

/-- The numerical case split for (5.1), with capacity implications left visible. -/
theorem sharper {P r s i c : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hi : 3 * r + 2 * s ≤ i) (hc : c = 1 ∨ c = 2) (hstrict : c + 1 ≤ i)
    (hcases : excess P (packingScore r s) ≤ 2 ∨ (P = 2 ∧ r = 0 ∧ s = 0 ∧ c = 2))
    (heq : excess P (packingScore r s) = 2 → 0 < packingScore r s →
      s = 0 ∧ (i ≤ 3 * r + 1 → c = 2)) :
    6 * P ≤ 2 * i + 3 * c ∧
      (6 * P = 2 * i + 3 * c → c = 2 ∧ i = 3 * (P - 1) ∧
        ((P = 2 ∧ r = 0 ∧ s = 0) ∨ (r = P - 1 ∧ s = 0))) := by
  unfold excess packingScore at hcases heq
  omega

/-- Combine the individual (5.1) inequalities with the strict slot bound. -/
theorem sum_sharper (B : Finset ι) (P i c : ι → ℤ)
    (h : ∀ x ∈ B, 6 * P x ≤ 2 * i x + 3 * c x)
    {d j p : ℤ} (hi : ∑ x ∈ B, i x ≤ 2 * d + 3 * j - p)
    (hc : ∑ x ∈ B, c x ≤ d + j - 1) :
    6 * (∑ x ∈ B, P x) ≤ 2 * (2 * d + 3 * j - p) + 3 * (d + j - 1) := by
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at ht
  omega

/-- Equations (6.1) and (6.2), clearing the denominator three. -/
theorem cubic_deletion {P d j f p z sumP : ℤ}
    (hbalance : 2 * P + 4 * (d + j) - 14 + 2 * f + 4 * p + 4 * z = 2 * sumP)
    (hupper : 6 * sumP ≤ 2 * (2 * d + 3 * j - p) + 3 * (d + j - 1)) :
    5 * d + 3 * j + 6 * f + 14 * p + 12 * z ≤ 39 - 6 * P := by omega

/-- Degree restrictions from (6.2) alone, prior to the saturation arguments
in Lemma 7. Every case still needing a geometric exclusion is retained. -/
theorem degree_cases {P d j f p z : ℤ}
    (hP : 2 ≤ P) (hj : 0 ≤ j) (hf : 0 ≤ f) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (h : 5 * d + 3 * j + 6 * f + 14 * p + 12 * z ≤ 39 - 6 * P) :
    d ≤ 5 ∧ (d = 5 → P = 2 ∧ j = 0 ∧ f = 0 ∧ p = 0 ∧ z = 0) ∧
    (3 ≤ P → d ≤ 4 ∧
      (d = 4 → j = 0 ∧ f = 0 ∧ p = 0 ∧ z = 0) ∧
      (d = 3 → p = 0 ∧ z = 0 ∧ j + 2 * f ≤ 2)) := by omega

end Accounting
end JSP621
