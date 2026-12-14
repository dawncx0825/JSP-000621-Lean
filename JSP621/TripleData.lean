module
public import JSP621.MarkExpand
public import JSP621.TripleShared

/-! Interface for a critical reduction of a minimal family of
exterior requirements. Only one requirement may be nonsimple. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α]

/-- Positions left after accounting for all surviving requirements. -/
def toll (H G L C : System α) :=
  ∑ p ∈ verts C, (deg (H \ G) p - deg (L \ G) p + deg (G \ L) p)

structure TripleData (H G L : System α) (P : Finset (Occ α))
    (W : Finset α) (s k d : ℕ) (f : Finset α) : Prop where
  st : Step H H P
  eq : gap H P = 1
  gh : G ⊂ H
  cr : Critical L
  hn : ∀ e ∈ L, e.Nonempty
  gain : tau L = tau G + 1
  away : Disjoint W (verts L)
  marks : (L \ G).Nonempty
  le : (L \ G).card ≤ k
  budget : k + s ≤ 6
  max : k ≤ 3
  min : 3 ≤ s
  short : d ≤ 1
  extra : f ∈ L \ G → k + s ≤ 5
  paid : d = 1 → f ∈ L \ G
  value_gain : 2 * value unitCost H + 12 + 4 * (k - (L \ G).card : ℕ) +
    4 * (G \ L).card ≤ 2 * value unitCost L
  bill : (∑ C ∈ comps L, toll H G L C) ≤
    s + 3 * (k - (L \ G).card) + d + 3 * (G \ L).card
  sides : ∀ B ⊆ comps L, (∀ C ∈ B, C ⊆ G) →
    (B.biUnion (links H)).card ≤ s + 3 * (k - (L \ G).card) + d + (B.biUnion (links G)).card
  rescore : ∀ Q, Family H H Q → (∀ a ∈ Q, Disjoint W a.2) → amount H Q + s ≤ amount H P
  special : ∀ C ∈ comps L, ¬ C ⊆ G → ∃ Q, Family H C Q ∧
    2 * value unitCost C ≤ (amount H Q : ℤ) + toll H G L C + 2 * (C \ G).card +
      (if f ∈ C \ G then (6 - 2 * d : ℕ) else if (C \ G).card = 1 then 2 else 4 : ℕ)

end JSP621.Score
