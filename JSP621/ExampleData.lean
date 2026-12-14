module

public import JSP621.Blocks

/-! The explicit fourteen-point configuration of scripts/barrier14.py.
The certificates below are independent of the Python computations. -/

@[expose] public section

namespace JSP621.Example14

open Finset

def V : Finset ℕ := range 14
def I : Finset ℕ := {7,8,9,10,11,12,13}
def U : Finset ℕ := {2,4,6}

def R : Finset (Finset ℕ) := {{0,1,2},{0,3,4},{0,5,6},{1,3,5}}
def A : Finset (Finset ℕ) := {{9,4,6},{2,12,4}}
def B : Finset (Finset ℕ) :=
  {{2,7,8},{0,7,9},{7,10,11},{8,10,12},{8,11,13},{9,12,13}}
def H : Finset (Finset ℕ) := R ∪ A ∪ B

def left (i : ℕ) : ℕ := ([0,2,0,7,8,9,10,11,12,13] : List ℕ)[i]?.getD 0
def right (i : ℕ) : ℕ := ([0,12,9,4,2,6,0,3,1,5] : List ℕ)[i]?.getD 0

def savings : Finset (Finset ℕ) :=
  {{3,6,7,8,12},{1,6,7,8,12},{1,4,7,8,9},{2,3,6,10,13},
   {0,2,4,10,13},{0,1,7,8,9},{0,1,4,10,13},{0,1,2,10,13},
   {0,1,2,8,9},{0,1,2,9,11},{0,1,2,9,10},{0,1,4,7,8}}

abbrev meets (G : Finset (Finset ℕ)) (T : Finset ℕ) : Prop :=
  ∀ e ∈ G, (e ∩ T).Nonempty

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 4096

theorem structure_check :
    H.biUnion id = V ∧ H.card = 12 ∧
    (∀ e ∈ H, e.card = 3) ∧
    (H.filter fun e => Disjoint e I) = R ∧
    R.biUnion id = V \ I ∧
    (∑ e ∈ H \ B, (e ∩ I).card) = 2 := by decide +kernel

theorem left_check : (Block.base 0).image (Finset.image left) = B ∧
    Block.interior.image left = I ∧ Block.ends.image left = {2,0} ∧
    ∀ i ∈ Block.ends ∪ Block.interior, ∀ j ∈ Block.ends ∪ Block.interior,
      left i = left j → i = j := by decide +kernel

theorem right_check : (Block.base 1).image (Finset.image right) = R ∪ A ∧
    Block.interior.image right = V \ I ∧ Block.ends.image right = {12,9} ∧
    ∀ i ∈ Block.ends ∪ Block.interior, ∀ j ∈ Block.ends ∪ Block.interior,
      right i = right j → i = j := by decide +kernel

theorem savings_check : ∀ e ∈ H, ∃ T ∈ savings, T.card = 5 ∧ meets (H.erase e) T := by
  decide +kernel

theorem no_five : ∀ T ∈ V.powersetCard 5, ¬ meets H T := by
  decide +kernel

/-- Gap three for all proper subfamilies of at least two edges.
In particular the F and Q configurations cannot fit. -/
theorem gap_check : ∀ J ∈ H.powerset, 2 ≤ J.card → J.card < 12 →
    J.card + 3 ≤ (J.biUnion id).card := by decide +kernel

theorem exterior_minima :
    ((V \ I).powerset.filter (fun T => T.card ≤ 2 ∧ meets R T)) =
      {{0,1},{0,3},{0,5}} := by decide +kernel

end JSP621.Example14
