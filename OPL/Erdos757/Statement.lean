module

public import Mathlib

/-!
# Erdős problem #757: definitions

`IsSidon` and `Erdos757.IsAdmissible` are copied verbatim from google-deepmind/formal-conjectures
(commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53):
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` and
`FormalConjectures/ErdosProblems/757.lean`.

Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0.
-/

@[expose] public section

open scoped Pointwise

/-- A Sidon set is a set, such that such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos757

/-- We say that `c` is admissible if, for any finite set `A` such that every four-element
subset `B` determines at least five positive differences, there exists a Sidon subset `S`
of size at least `c * A.ncard`. The difference condition is equivalent to
`11 ≤ (B - B).ncard`. -/
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

end Erdos757
