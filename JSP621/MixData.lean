module
public import JSP621.MixedCut
public import JSP621.Forget
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α]

structure MixData (H G L : System α) (a : Occ α) (P : Finset (Occ α))
    (T : Finset α) : Prop where
  st : Step H H P
  eq : gap H P = 2
  valid : Valid H H a
  one : score H a.1 a.2 = 1
  old : G ⊆ del H a.2
  new : L ⊆ insert T G
  lt : T ∈ L
  out : T ∉ H
  cr : Critical L
  cl : ClassQ L
  small : size L < size H
  sep : Disjoint (verts L) a.2
  gain : 2 * value unitCost H + 4 * (G \ L).card ≤ 2 * value unitCost L
  lost : 1 ≤ (G \ L).card
  bound : (positions (G \ L) (verts L)).card + 1 ≤ 3 * (G \ L).card
  restore : ∀ z ∈ verts L, deg (H \ G) z ≤ deg ({T} : System α) z

end JSP621.Score
