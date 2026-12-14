module
public import JSP621.FiveBad

/-! The two requirements use all five letters of a rectangular grid.
The two letters of ordinary degree at most one lie on opposite sides. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α]

structure GridData (H N B : System α) (F P T V : Finset α) : Prop where
  first : FirstQ H
  sn : size N ≤ size H
  lin : IsL3 N
  cr : Critical N
  co : Connected N
  rob : Robust N
  cl : ClassQ B
  bs : B ⊂ N
  two : P.card = 2
  three : T.card = 3
  sep : Disjoint P T
  cover : F ⊆ P ∪ T
  left : (P \ F).card = 1
  right : (T \ F).card = 2
  low : ∀ x ∈ F, deg B x ≤ 1
  room : 7 ≤ V.card
  fresh : Disjoint V (verts (insert P (insert T B)))
  small : size (insert P (insert T B)) + 7 < size H
  lo : 6 ≤ value unitCost (insert P (insert T B))
  restore : ∀ x ∈ verts (insert P (insert T B)), x ∉ F →
    deg (N \ B) x = if x ∈ P ∪ T then 2 else 0
  arms : (links N B).card ≤ 6
  triple_out : T ∉ B

end JSP621.Score
