module

public import JSP621.CubicExceptions
public import JSP621.FiniteObstructions

/-!
Liu §10.1. A reduced finite test on the union of the two obstructions.
The first copy is a larger one (choose Q in a mixed pair). After the
subcubic reduction, new incidences on this copy use only rim points.
The fresh points, if any, have labels 8 and 9.
-/

@[expose] public section

namespace JSP621.Obstruction.Overlap

open Block

def allowed (A : Finset (Finset ℕ)) (n : ℕ) : Finset (Finset ℕ) :=
  (rim.powersetCard n).filter fun e => ∀ f ∈ A, (e ∩ f).card ≤ 1

def extensions (A : Finset (Finset ℕ)) : Finset (Finset (Finset ℕ)) :=
  ((allowed A 3).image fun e => {e}) ∪
  (allowed A 2).biUnion fun u =>
    ((allowed A 2).filter fun v => (u ∩ v) = ∅).biUnion fun v =>
      insert {insert 8 u, insert 8 v}
        ((rim \ (u ∪ v)).image fun i => {insert 8 u, insert 9 v, {8,9,i}})

def valence (B : Finset (Finset ℕ)) (x : ℕ) : ℕ := (B.filter (x ∈ ·)).card

/-- Necessary properties only. Exclusions below use actual injections. -/
abbrev shape (B : Finset (Finset ℕ)) : Prop :=
  (B.biUnion id).card = B.card + 2 ∧
  (∀ i ∈ B.biUnion id, 2 ≤ valence B i) ∧
  (B.card = 6 → ∀ e ∈ B, ∃ i ∈ e, valence B i = 3)

abbrev second (A : Finset (Finset ℕ)) (T : Finset ℕ) (X : Finset (Finset ℕ)) : Prop :=
  ∃ J ∈ A.powerset, T ∈ J ∧ 5 ≤ X.card + J.card ∧
    X.card + J.card ≤ A.card ∧ shape (X ∪ J)

def spoke : Finset ℕ := {0,1,6}
def row : Finset ℕ := {0,2,4}

def maps : Finset (List ℕ) :=
  {[0,2,6,5,1,8,4,3], [0,4,3,6,8,5,2], [0,4,6,3,1,8,2,5],
   [0,2,5,6,8,3,4], [1,5,2,6,8,4,3], [1,3,4,6,8,2,5],
   [0,6,3,5,8,4,1], [0,8,1,5,6,2,3], [0,6,5,3,8,2,1], [0,8,1,3,6,4,5],
   [0,2,5,6,7,3,4], [1,5,2,6,7,4,3], [0,7,4,6,2,8,5,3], [1,7,3,6,5,8,2,4]}

abbrev embeds (B : Finset (Finset ℕ)) (v : List ℕ) (U : Finset (Finset ℕ)) : Prop :=
  (∀ i ∈ B.biUnion id, ∀ j ∈ B.biUnion id, vertex v i = vertex v j → i = j) ∧
  B.image (Finset.image (vertex v)) ⊆ U

abbrev witness (U : Finset (Finset ℕ)) : Prop :=
  ∃ v ∈ maps, embeds five v U ∨ embeds six v U

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem count : (extensions five).card = 45 ∧ (extensions six).card = 92 := by
  decide +kernel

theorem check_F : ∀ T ∈ ({spoke,row} : Finset (Finset ℕ)), ∀ X ∈ extensions five,
    second five T X → witness ((five ∪ X).erase T) := by
  decide +kernel

theorem check_Q : ∀ X ∈ extensions six, second six spoke X →
    six ∪ X = K ∨ witness ((six ∪ X).erase spoke) := by
  decide +kernel

end JSP621.Obstruction.Overlap
