module
public import JSP621.TwoBlocks

/-! If an edge of F is expanded with two different pairs from that
edge as arms, the six resulting edges form a block.
The first two labels are the detached endpoints of the arms. -/
@[expose] public section
namespace JSP621.Score.FTable
open Finset Block

abbrev Row := Finset (Fin 9)
def F : Finset Row := {{2,3,4},{2,5,6},{2,7,8},{3,5,7},{4,6,8}}
def kind (p A B : Row) : Fin 3 := if 2 ∉ p then 1 else if 2 ∈ A ∧ 2 ∈ B then 2 else 0

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem covers : ∀ p ∈ F, ∀ e ∈ F, ∀ i ∈ e, i ∉ p →
    ∃ r ∈ F.erase p, i ∈ r ∧ ∃ j ∈ p, j ∈ r := by
  decide +kernel

def labels (p A B : Row) : ℕ → Fin 9 :=
  if 2 ∉ p ∧ 3 ∈ p ∧ 7 ∉ A ∧ 5 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 2 | 7 => 4 | 8 => 6 | 9 => 8 | _ => 2) else
  if 2 ∉ p ∧ 3 ∈ p ∧ 5 ∉ A ∧ 7 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 7 | 5 => 5 | 6 => 2 | 7 => 4 | 8 => 8 | 9 => 6 | _ => 2) else
  if 2 ∉ p ∧ 5 ∈ p ∧ 7 ∉ A ∧ 3 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 7 | 6 => 2 | 7 => 6 | 8 => 4 | 9 => 8 | _ => 2) else
  if 2 ∉ p ∧ 5 ∈ p ∧ 3 ∉ A ∧ 7 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 7 | 5 => 3 | 6 => 2 | 7 => 6 | 8 => 8 | 9 => 4 | _ => 2) else
  if 2 ∉ p ∧ 7 ∈ p ∧ 5 ∉ A ∧ 3 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 7 | 4 => 3 | 5 => 5 | 6 => 2 | 7 => 8 | 8 => 4 | 9 => 6 | _ => 2) else
  if 2 ∉ p ∧ 7 ∈ p ∧ 3 ∉ A ∧ 5 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 7 | 4 => 5 | 5 => 3 | 6 => 2 | 7 => 8 | 8 => 6 | 9 => 4 | _ => 2) else
  if 2 ∉ p ∧ 4 ∈ p ∧ 8 ∉ A ∧ 6 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 6 | 5 => 8 | 6 => 2 | 7 => 3 | 8 => 5 | 9 => 7 | _ => 2) else
  if 2 ∉ p ∧ 4 ∈ p ∧ 6 ∉ A ∧ 8 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 8 | 5 => 6 | 6 => 2 | 7 => 3 | 8 => 7 | 9 => 5 | _ => 2) else
  if 2 ∉ p ∧ 6 ∈ p ∧ 8 ∉ A ∧ 4 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 4 | 5 => 8 | 6 => 2 | 7 => 5 | 8 => 3 | 9 => 7 | _ => 2) else
  if 2 ∉ p ∧ 6 ∈ p ∧ 4 ∉ A ∧ 8 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 8 | 5 => 4 | 6 => 2 | 7 => 5 | 8 => 7 | 9 => 3 | _ => 2) else
  if 2 ∉ p ∧ 8 ∈ p ∧ 6 ∉ A ∧ 4 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 8 | 4 => 4 | 5 => 6 | 6 => 2 | 7 => 7 | 8 => 3 | 9 => 5 | _ => 2) else
  if 2 ∉ p ∧ 8 ∈ p ∧ 4 ∉ A ∧ 6 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 8 | 4 => 6 | 5 => 4 | 6 => 2 | 7 => 7 | 8 => 5 | 9 => 3 | _ => 2) else
  if 3 ∈ p ∧ 4 ∉ A ∧ 3 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 2 | 9 => 8 | _ => 2) else
  if 3 ∈ p ∧ 4 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 4 | 6 => 5 | 7 => 7 | 8 => 6 | 9 => 8 | _ => 2) else
  if 3 ∈ p ∧ 2 ∉ A ∧ 4 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 2 | 5 => 4 | 6 => 5 | 7 => 7 | 8 => 6 | 9 => 8 | _ => 2) else
  if 4 ∈ p ∧ 3 ∉ A ∧ 4 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 8 | 8 => 2 | 9 => 7 | _ => 2) else
  if 4 ∈ p ∧ 3 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 8 | 8 => 5 | 9 => 7 | _ => 2) else
  if 4 ∈ p ∧ 2 ∉ A ∧ 3 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 8 | 8 => 5 | 9 => 7 | _ => 2) else
  if 5 ∈ p ∧ 6 ∉ A ∧ 5 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 3 | 8 => 2 | 9 => 4 | _ => 2) else
  if 5 ∈ p ∧ 6 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | 6 => 7 | 7 => 3 | 8 => 8 | 9 => 4 | _ => 2) else
  if 5 ∈ p ∧ 2 ∉ A ∧ 6 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 2 | 5 => 6 | 6 => 7 | 7 => 3 | 8 => 8 | 9 => 4 | _ => 2) else
  if 6 ∈ p ∧ 5 ∉ A ∧ 6 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 5 | 5 => 8 | 6 => 7 | 7 => 4 | 8 => 2 | 9 => 3 | _ => 2) else
  if 6 ∈ p ∧ 5 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 2 | 5 => 5 | 6 => 8 | 7 => 4 | 8 => 7 | 9 => 3 | _ => 2) else
  if 6 ∈ p ∧ 2 ∉ A ∧ 5 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 2 | 5 => 5 | 6 => 8 | 7 => 4 | 8 => 7 | 9 => 3 | _ => 2) else
  if 7 ∈ p ∧ 8 ∉ A ∧ 7 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 7 | 4 => 8 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 2 | 9 => 6 | _ => 2) else
  if 7 ∈ p ∧ 8 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 7 | 4 => 2 | 5 => 8 | 6 => 3 | 7 => 5 | 8 => 4 | 9 => 6 | _ => 2) else
  if 7 ∈ p ∧ 2 ∉ A ∧ 8 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 7 | 4 => 2 | 5 => 8 | 6 => 3 | 7 => 5 | 8 => 4 | 9 => 6 | _ => 2) else
  if 8 ∈ p ∧ 7 ∉ A ∧ 8 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 8 | 4 => 7 | 5 => 4 | 6 => 3 | 7 => 6 | 8 => 2 | 9 => 5 | _ => 2) else
  if 8 ∈ p ∧ 7 ∉ A ∧ 2 ∉ B then
    (fun | 1 => 0 | 2 => 1 | 3 => 8 | 4 => 2 | 5 => 7 | 6 => 4 | 7 => 6 | 8 => 3 | 9 => 5 | _ => 2) else
  if 8 ∈ p ∧ 2 ∉ A ∧ 7 ∉ B then
    (fun | 1 => 1 | 2 => 0 | 3 => 8 | 4 => 2 | 5 => 7 | 6 => 4 | 7 => 6 | 8 => 3 | 9 => 5 | _ => 2) else
  fun _ => 0

theorem expand : ∀ p ∈ F, ∀ A ∈ p.powersetCard 2, ∀ B ∈ p.powersetCard 2,
    A ≠ B → (∀ i ∈ ends ∪ interior, ∀ j ∈ ends ∪ interior,
      labels p A B i = labels p A B j → i = j) ∧
    edges (kind p A B) (labels p A B) = insert (insert 0 A) (insert (insert 1 B) (F.erase p)) ∧
    0 ∉ inside (labels p A B) ∧ 1 ∉ inside (labels p A B) := by
  decide +kernel

end JSP621.Score.FTable
