module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Liu, §2.2, table (2.1). The three blocks use the numbering of the paper;
`b : Fin 3` numbers the rows starting at zero.  Quantification over
subsets uses `Finset.powerset` or `Finset.powersetCard` directly.
-/

@[expose] public section

namespace JSP621.Block

def interior : Finset ℕ := {3, 4, 5, 6, 7, 8, 9}
def ends : Finset ℕ := {1, 2}

def base (b : Fin 3) : Finset (Finset ℕ) :=
  if b = 0 then {{1,3,4}, {2,3,5}, {3,6,7}, {4,6,8}, {4,7,9}, {5,8,9}}
  else if b = 1 then {{1,3,4}, {2,3,5}, {3,6,7}, {4,6,8}, {5,6,9}, {7,8,9}}
  else {{1,8,3}, {2,8,4}, {8,5,6}, {8,7,9}, {3,5,7}, {4,6,9}}

def universal (b : Fin 3) : Finset ℕ := if b = 2 then {5,6,7,9} else {6,7,8,9}

/-- E consists of already chosen ends, R of chosen interior points. -/
abbrev hits (b : Fin 3) (E R : Finset ℕ) : Prop :=
  ∀ e ∈ base b, ∃ x ∈ e, x ∈ E ∨ x ∈ R

def cost (E : Finset ℕ) : ℕ := if E = ends then 2 else 3

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem lower : ∀ b : Fin 3, ∀ E ∈ ends.powerset, ∀ R ∈ interior.powerset,
    R.card < cost E → ¬ hits b E R := by
  decide +kernel

def optima (b : Fin 3) (E : Finset ℕ) : Finset (Finset ℕ) :=
  (interior.powersetCard (cost E)).filter (hits b E)

theorem mem_optima {b : Fin 3} {E R : Finset ℕ} :
    R ∈ optima b E ↔ R ⊆ interior ∧ R.card = cost E ∧ hits b E R := by
  simp only [optima, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem attained : ∀ b : Fin 3, ∀ E ∈ ends.powerset, (optima b E).Nonempty := by
  decide +kernel

/-- All points that can be prescribed in a minimum for a given state. -/
theorem prescriptions : ∀ b : Fin 3, ∀ E ∈ ends.powerset,
    (optima b E).biUnion id = if E = ends then universal b else interior := by
  decide +kernel

abbrev possible (b : Fin 3) (E X : Finset ℕ) : Prop :=
  ∃ R ∈ optima b E, X ⊆ R

theorem two_points : ∀ b : Fin 3, ∀ X ∈ interior.powersetCard 2,
    possible b {1} X ∨ possible b {2} X := by
  decide +kernel

theorem incompatible : ∀ b : Fin 3, ∀ X ∈ interior.powersetCard 2, ¬ possible b ∅ X →
    (X ∩ universal b).Nonempty ∧ (∃ e ∈ base b, X ⊆ e) ∧ ¬ possible b ends X := by
  decide +kernel

def degree (b : Fin 3) (x : ℕ) := ((base b).filter (x ∈ ·)).card

theorem incidence : ∀ b : Fin 3,
    (base b).card = 6 ∧ (base b).biUnion id = ends ∪ interior ∧
    (∀ e ∈ base b, e.card = 3 ∧ 2 ≤ (e ∩ interior).card) ∧
    (∀ e ∈ base b, ∀ f ∈ base b, e ≠ f → (e ∩ f).card ≤ 1) ∧
    (∑ x ∈ interior, degree b x) = 16 ∧
    (∀ x ∈ ends, degree b x = 1) ∧ (∀ x ∈ interior, 2 ≤ degree b x) ∧
    (∀ e ∈ base b, 1 ∈ e → ∀ f ∈ base b, 2 ∈ f →
        ∃ x ∈ e ∩ f, x ∈ interior ∧ 3 ≤ degree b x) := by
  decide +kernel

theorem gaps : ∀ b : Fin 3, ∀ J ∈ (base b).powerset,
    (0 < J.card → J.card < (J.biUnion id ∩ interior).card) ∧
    (2 ≤ J.card → J.card + 3 ≤ (J.biUnion id).card) := by
  decide +kernel

end JSP621.Block
