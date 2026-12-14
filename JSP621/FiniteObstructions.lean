module

public import JSP621.BlockLifts

/-!
Liu §§10–11. Direct finite comparisons on labeled points. The intersection
tests below concern the single displayed union K. They do not classify
which unions of two copies can occur in a circuit.
-/

@[expose] public section

namespace JSP621.Obstruction

open Block

def rim : Finset ℕ := Finset.range 6

def six : Finset (Finset ℕ) := {{6,0,1}, {7,1,2}, {6,2,3}, {7,3,4}, {6,4,5}, {7,5,0}}

def eight : Finset ℕ := Finset.range 8

abbrev covers (H : Finset (Finset ℕ)) (R : Finset ℕ) : Prop :=
  ∀ e ∈ H, (e ∩ R).Nonempty

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem gaps : ∀ H ∈ ({five, six} : Finset (Finset (Finset ℕ))),
    (H.biUnion id).card = H.card + 2 ∧
    ∀ J ∈ H.powerset, 2 ≤ J.card → J.card < H.card → J.card + 3 ≤ (J.biUnion id).card := by
  decide +kernel

theorem six_noncritical : covers six {6,7} ∧
    ∀ e ∈ six, ∀ R ∈ eight.powerset, R.card < 2 → ¬ covers (six.erase e) R := by
  decide +kernel

/-- The displayed nine-point union in §10.1. -/
def K : Finset (Finset ℕ) :=
  {{0,1,6}, {0,3,8}, {0,5,7}, {1,2,7}, {1,4,8}, {2,3,6}, {3,4,7}, {4,5,6}}

def contacts : Finset ℕ := {2,5,8}

def reduced : Finset (Finset ℕ) := K.erase {0,3,8}

def nine : Finset ℕ := Finset.range 9

def required (X : Finset ℕ) : ℕ := max 3 (2 + X.card)

/-- Cost at most 3,3,4,5, according to the number of prescribed contacts. -/
theorem K_upper : ∀ X ∈ contacts.powerset, ∃ R ∈ nine.powersetCard (required X),
    X ⊆ R ∧ covers K R := by
  decide +kernel

/-- Even with the edge 038 omitted the same lower bound holds. -/
theorem K_lower : ∀ R ∈ nine.powerset, covers reduced R →
    required (R ∩ contacts) ≤ R.card := by
  decide +kernel

theorem K_redundant {R : Finset ℕ} (hR : R ⊆ nine) (hr : covers reduced R) :
    ∃ S ⊆ nine, R ∩ contacts ⊆ S ∧ S.card ≤ R.card ∧ covers K S := by
  obtain ⟨S, hS, hs, hc⟩ := K_upper _ (Finset.mem_powerset.mpr
    (Finset.inter_subset_right (s₁ := R) (s₂ := contacts)))
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  exact ⟨S, hsub, hs, hcard.le.trans (K_lower _ (Finset.mem_powerset.mpr hR) hr), hc⟩

/-- Local cost after the 03 merge and insertion of z12 and ℓ45. -/
def mergeCost (C : Finset ℕ) : ℕ :=
  max 1 ((if (C ∩ {0,3}).Nonempty then 1 else 0) + (C ∩ {1,2}).card) +
    max 1 (C ∩ {4,5}).card

/-- All 64 choices of missed arms in the comparison of §11.1. -/
theorem merge_comparison : ∀ C ∈ rim.powerset, ∃ R ∈ seven.powerset,
    C ⊆ R ∧ R.card ≤ mergeCost C + 1 ∧ covers five R := by
  decide +kernel

end JSP621.Obstruction
