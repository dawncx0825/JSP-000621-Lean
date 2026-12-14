module
public import JSP621.TerminalInsert

/-! Replacing the third point of a terminal pair edge by the old leaf. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset

def shortModel {α : Type*} [DecidableEq α] (G : System α) (t u v w : α) : System α :=
  insert {t,u,v} (G.erase {u,v,w})

structure Short {α : Type*} [DecidableEq α] (H G : System α) (f l : Finset α)
    (x y t u v w r s : α) : Prop where
  term : Terminal H G f l x y t
  edge : ({u,v,w} : Finset α) ∈ G
  left : f = {x,u,r}
  right : l = {y,v,s}
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  cl : ClassQ (shortModel G t u v w)
  small : size (shortModel G t u v w) < size H
  tau_eq : tau (shortModel G t u v w) = tau G + 1
  val : 3 ≤ value unitCost (shortModel G t u v w)
  retained : ∀ K ⊆ shortModel G t u v w, tau K = tau (shortModel G t u v w) →
    ({t,u,v} : Finset α) ∈ K

end JSP621.Score
