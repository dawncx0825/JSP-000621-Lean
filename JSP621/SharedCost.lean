module
public import JSP621.SharedArms
public import JSP621.SharedDelete
public import JSP621.SharpDegree

/-! Bookkeeping data for deleting a high vertex outside the common row. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α]

def SharedSpecial (S : System α) (T : Finset α) : Prop :=
  (∃ Q, Family (S.erase T) S Q ∧ gap S Q ≤ 4 ∧
    (gap S Q = 4 → ∀ a ∈ Q, score S a.1 a.2 = 2)) ∨
  (value unitCost S = 3 ∧ Copy S ∧ S.card = 5 ∧ Compatible S)

def SharedInd (N : System α) (T : Finset α) : Prop :=
  ∀ S ⊂ N, Critical S → Connected S → T ∈ S → SharedSpecial S T

structure SharedCost (N K S : System α) (T : Finset α) (v : α) (c : System α → ℕ) : Prop where
  sub : K ⊆ del N {v}
  cost : tau K + 1 = tau N
  crit : Critical K
  tk : T ∈ K
  special : S ∈ comps K
  ts : T ∈ S
  result : SharedSpecial S T
  ordinary : ∀ C ∈ (comps K).erase S, Sharp N C (c C)
  slot : ∀ C ∈ comps K, Slots N C (c C)
  slots : (∑ C ∈ comps K, c C) < (N \ K).card
  base : (∃ Q, Family (S.erase T) S Q ∧ gap S Q ≤ 4 ∧
    (∀ a ∈ Q, 0 < score S a.1 a.2) ∧
    (gap S Q = 4 → ∀ a ∈ Q, score S a.1 a.2 = 2)) ∧ c S = 1 ∨
    (value unitCost S = 3 ∧ Copy S ∧ S.card = 5 ∧ Compatible S) ∧ c S = 2
  degree : 4 ≤ deg N v
  support : verts K = (verts N).erase v
  lower : value unitCost K = 2 * ((N \ K).card : ℤ) - 4
  slack : 6 * value unitCost S + 1 ≥
    2 * ((incidences N S).card : ℤ) + 3 * (c S : ℤ) + 3 * ((N \ K).card - 4 : ℤ) + 2 * (deg N v - 4 : ℤ)
end JSP621.Score
