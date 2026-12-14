module
public import JSP621.FiveModelTransfer
public import JSP621.MarkPair

/-! A distinguished component after the replacement in §14. The
mark T is chosen on a deleted arm whenever possible. The optional
edge X is absent, a pair, or an ordinary triple. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α]

def columnBase (C : System α) (T V X : Finset α) :=
  ((C.erase T).erase V).erase X

def columnOrd (C : System α) (T X : Finset α) :=
  if X.card = 2 then (C.erase X).erase T else C.erase T

structure ColumnBill (H C : System α) (z : α) (T V X : Finset α) (fee : α → ℕ) : Prop where
  first : FirstQ H
  cr : Critical C
  co : Connected C
  cl : ClassQ (columnOrd C T X)
  linear : ∀ e ∈ C, e ≠ T → (e ∩ T).card ≤ 1
  small : size C + 6 < size H
  pool : ∃ U : Finset α, 4 ≤ U.card ∧ Disjoint U (verts C)
  three : T.card = 3
  zt : z ∈ T
  zv : z ∈ V
  zx : z ∉ X
  low : ∀ x ∈ V, x ≠ z → deg C x ≤ 2
  separate : Disjoint V X
  leaf : z ∉ verts C → X ∉ C → ∃ x, deg C x = 1
  save : T ∈ C → X ∉ C → ∃ Y ⊆ verts C, Y.card = 4 ∧ z ∉ Y ∧
    2 ≤ deg C z ∧ ∀ x ∈ Y, 3 ≤ deg C x + fee x
  pair : X ∈ C → X.card = 2 → ∃ y ∈ X, 0 < fee y
  pay : ∀ b, Valid (columnBase C T V X) C b →
    3 ≤ (positions (C \ b.1) b.2).card + ∑ x ∈ b.2, fee x

def columnPrice (C : System α) (z : α) (X : Finset α) : ℤ :=
  2 + (if z ∈ verts C then 2 else 0) + (if X ∈ C ∧ X.card = 3 then 2 else 0)

def columnPair (C : System α) (X : Finset α) : ℤ :=
  if X ∈ C ∧ X.card = 2 then 1 else 0

def ColumnEstimate (C : System α) (z : α) (X : Finset α) (fee : α → ℕ) : Prop :=
  6 * (value unitCost C - 2 * columnPair C X) + columnPair C X ≤
    2 * (∑ x ∈ verts C, (fee x : ℤ)) + 3 * columnPrice C z X

end JSP621.Score
