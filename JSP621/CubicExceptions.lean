module

public import JSP621.CubicLinks
public import JSP621.BlockLifts

/-!
The exceptions (6.3) of Liu §6.1. Label 0 stands for the deleted vertex.
The copies of F are certified by giving explicit maps on all seven labels.
-/

@[expose] public section

namespace JSP621.Block

def links (L : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  L.image (insert 0)

def core (b : Fin 3) (L : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  ((base b).filter (fun e => e ∩ ends = ∅)) ∪ links L

def fullDegree (b : Fin 3) (L : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  ((base b ∪ links L).filter (x ∈ ·)).card

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem six_circuit : ∀ b : Fin 3, ∀ L ∈ sixHits b,
    (core b L).card = 7 ∧ ((core b L).biUnion id).card = 8 ∧
    (∀ J ∈ (core b L).powerset, 0 < J.card → J.card < 7 →
      J.card + 2 ≤ (J.biUnion id).card) ∧
    ∃ i ∈ interior, 4 ≤ fullDegree b L i := by
  decide +kernel

/-- Each list gives the images of 0,1,2,3,4,5,h, in that order. -/
def copies (b : Fin 3) (L : Finset (Finset ℕ)) : Finset (List ℕ) :=
  if b = 0 then
    if {3,8} ∈ L then {[0,6,5,8,7,4,9], [0,9,3,7,8,4,6], [3,8,6,9,7,5,0]}
    else {[0,7,5,9,6,4,8], [0,8,3,6,9,4,7], [3,9,6,5,7,8,0]}
  else if b = 1 then
    if {3,8} ∈ L then {[0,3,4,6,9,7,8], [0,4,5,6,7,8,9], [0,5,3,6,8,9,7]}
    else {[0,3,5,6,8,7,9], [0,4,3,6,9,8,7], [0,5,4,6,7,9,8]}
  else
    if {3,6} ∈ L then {[0,5,4,6,7,8,9], [0,9,3,7,6,8,5], [3,6,5,9,7,4,0]}
    else {[0,6,3,5,9,8,7], [0,7,4,9,5,8,6], [3,9,5,4,7,6,0]}

def vertex (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def copyEdges (v : List ℕ) : Finset (Finset ℕ) :=
  five.image (Finset.image (vertex v))

theorem six_copies : ∀ b : Fin 3, ∀ L ∈ sixHits b,
    (∀ v ∈ copies b L, (∀ i ∈ seven, ∀ j ∈ seven, vertex v i = vertex v j → i = j) ∧
      copyEdges v ⊆ core b L) ∧
    ((copies b L).image (fun v => seven.image (vertex v))).card = 3 ∧
    (∃ v ∈ copies b L, ∃ w ∈ copies b L,
      seven.image (vertex v) ≠ seven.image (vertex w) ∧ 2 ≤ (copyEdges v ∩ copyEdges w).card) := by
  decide +kernel

theorem three_contacts : ∀ b : Fin 3, ∀ L ∈ threeHits b,
    b = 2 ∧ L.biUnion id ∈ base b ∧ 4 ≤ fullDegree b L 8 ∧
    (∀ x ∈ L.biUnion id, ∃ e ∈ base b, x ∈ e ∧ 8 ∈ e ∧ e ≠ L.biUnion id) := by
  decide +kernel

end JSP621.Block
