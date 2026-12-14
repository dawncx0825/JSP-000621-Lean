module
public import JSP621.Demand

/-! Interface for replacing two defective blocks by the two demands.
The notation does not assume any particular edge label for an insertion. -/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block

variable {α : Type*} [DecidableEq α]

def armEdge (f : Finset α) (u p : α) := insert p (f.erase u)

def exterior (H : System α) (a b : Occ α) := del H (a.2 ∪ b.2)

def replaceTwo (H : System α) (a b : Occ α) (A B : Finset α) :=
  insert A (insert B (exterior H a b))

/-- The exact data for the bookkeeping after insertion, before
choosing any labels for the two new edges. -/
structure Replacement (H : System α) (a b : Occ α) (f j : Finset α) (u v p q : α) : Prop where
  endA : p ∈ verts a.1 \ a.2
  endB : q ∈ verts b.1 \ b.2
  removed : H \ exterior H a b = a.1 ∪ b.1 ∪ ({f,j} : System α)
  supportA : armEdge f u p ⊆ verts (exterior H a b)
  supportB : armEdge j v q ⊆ verts (exterior H a b)
  cardA : (armEdge f u p).card = f.card
  cardB : (armEdge j v q).card = j.card
  disjoint : Disjoint (armEdge f u p) (armEdge j v q)
  newA : armEdge f u p ∉ exterior H a b
  newB : armEdge j v q ∉ exterior H a b
  availableA : ∀ z ∈ armEdge f u p, Available (exterior H a b) z
  availableB : ∀ z ∈ armEdge j v q, Available (exterior H a b) z
  un : ∀ T, IsTauSet (exterior H a b) T → (armEdge f u p ∩ T).Nonempty →
    Disjoint (armEdge j v q) T
  outsideA : f ∈ H \ exterior H a b
  outsideB : j ∈ H \ exterior H a b
  distinct : f ≠ j
  vertices : (verts (exterior H a b)).card + 14 ≤ (verts H).card
  edges : (exterior H a b).card + 14 = H.card
  drop : tau H = tau (exterior H a b) + 6

end JSP621.Score
