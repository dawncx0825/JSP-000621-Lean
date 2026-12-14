module

public import JSP621.Blocks

/-!
Liu §6.1. We classify the traces of two or three links on one block.
Each trace is a singleton or a pair, and a pair cannot lie in a base edge.
The traces are mutually disjoint. All tests use finite quantification
over subsets, and all witnesses are checked in Lean.
-/

@[expose] public section

namespace JSP621.Block

def parts (b : Fin 3) : Finset (Finset ℕ) :=
  (interior.powersetCard 1 ∪ interior.powersetCard 2).filter fun P =>
    ∀ e ∈ base b, (P ∩ e).card ≤ 1

def layouts (b : Fin 3) (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  ((parts b).powersetCard n).filter fun L =>
    3 ≤ (L.biUnion id).card ∧ ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q) = ∅

abbrev realizes (b : Fin 3) (L : Finset (Finset ℕ)) (E : Finset ℕ) : Prop :=
  ∃ R ∈ optima b E, ∀ P ∈ L, (R ∩ P).Nonempty

/-- An exterior end plus three interior points, both ends plus two
interior points, or the off-point from a singleton and three interior
points. The last option requires no hit on that singleton. -/
abbrev feasible (b : Fin 3) (L : Finset (Finset ℕ)) : Prop :=
  realizes b L {1} ∨ realizes b L {2} ∨ realizes b L ends ∨
    ∃ P ∈ L, P.card = 1 ∧ realizes b (L.erase P) ∅

def sixHits (b : Fin 3) : Finset (Finset (Finset ℕ)) :=
  if b = 0 then {{{3,8},{5,7},{6,9}}, {{3,9},{5,6},{7,8}}}
  else if b = 1 then {{{3,8},{4,9},{5,7}}, {{3,9},{4,7},{5,8}}}
  else {{{3,6},{4,7},{5,9}}, {{3,9},{4,5},{6,7}}}

def threeHits (b : Fin 3) : Finset (Finset (Finset ℕ)) :=
  if b = 2 then {{{3},{5},{7}}, {{4},{6},{9}}} else ∅

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem two_link_count : (layouts 0 2).card + (layouts 1 2).card + (layouts 2 2).card = 140 := by
  decide +kernel

theorem two_link_test : ∀ b : Fin 3, ∀ L ∈ layouts b 2, ∀ z ∈ ends,
    realizes b L {z} := by
  decide +kernel

theorem three_link_count : (layouts 0 3).card + (layouts 1 3).card + (layouts 2 3).card = 430 := by
  decide +kernel

theorem three_link_test : ∀ b : Fin 3,
    (layouts b 3).filter (fun L => ¬ feasible b L) = sixHits b ∪ threeHits b := by
  decide +kernel

end JSP621.Block
