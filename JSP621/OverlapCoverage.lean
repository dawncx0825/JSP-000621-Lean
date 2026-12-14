module

public import JSP621.Overlap

/-!
Completeness of the compact extension census on the normalized labels.
All possible new triples use old rim points or at most two fresh labels.
-/

@[expose] public section

namespace JSP621.Obstruction.Overlap

def fresh (y : Fin 3) : Finset ℕ :=
  if y = 0 then ∅ else if y = 1 then {8} else {8,9}

def pool (A : Finset (Finset ℕ)) (y : Fin 3) : Finset (Finset ℕ) :=
  ((rim ∪ fresh y).powersetCard 3).filter fun e => ∀ f ∈ A, (e ∩ f).card ≤ 1

abbrev admissibleTrace (X : Finset (Finset ℕ)) (y : Fin 3) : Prop :=
  (∀ i ∈ fresh y, 2 ≤ valence X i) ∧
  (∀ i ∈ rim, valence X i ≤ 1) ∧
  (∀ e ∈ X, ∀ f ∈ X, e ≠ f → (e ∩ f).card ≤ 1)

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

theorem coverage : ∀ A ∈ ({Block.five,six} : Finset (Finset (Finset ℕ))), ∀ y : Fin 3,
    ∀ X ∈ (pool A y).powersetCard (y.val + 1), admissibleTrace X y → X ∈ extensions A := by
  decide +kernel

end JSP621.Obstruction.Overlap
