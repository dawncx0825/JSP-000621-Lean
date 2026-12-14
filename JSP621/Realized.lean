module
public import JSP621.WitnessRank

/-! An exterior witness with its labeling as in (13.1).
The two terminal pairs may occur in either order. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {W B : Family α} {X Y P : Finset α}

def Realized (W : Family α) (X Y : Finset α) : Prop :=
  (∃ f : Fin 6 ↪ α, W = FRows.map (rowEmbedding f) ∧
    ((X = {f 0,f 1} ∧ Y = {f 2,f 3}) ∨ (Y = {f 0,f 1} ∧ X = {f 2,f 3}))) ∨
  (∃ f : Fin 7 ↪ α, W = QRows.map (rowEmbedding f) ∧
    ((X = {f 0,f 1} ∧ Y = {f 2,f 3}) ∨ (Y = {f 0,f 1} ∧ X = {f 2,f 3})))

namespace Realized

theorem symm (d : Realized W X Y) : Realized W Y X := by
  rcases d with ⟨f,h,l⟩|⟨f,h,l⟩
  · exact Or.inl ⟨f,h,l.symm⟩
  exact Or.inr ⟨f,h,l.symm⟩

theorem witness (d : Realized W X Y) : Witness W X Y := by
  rcases d with ⟨f,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨f,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simpa only [map_insert,map_singleton] using witness_examples.1.map f
  · simpa only [map_insert,map_singleton] using witness_examples.2.1.map f
  · simpa only [map_insert,map_singleton] using witness_examples.2.2.1.map f
  simpa only [map_insert,map_singleton] using witness_examples.2.2.2.map f

theorem pair (d : Realized W X Y) : X.card = 2 := by
  rcases d with ⟨f,_,⟨rfl,_⟩|⟨_,rfl⟩⟩|⟨f,_,⟨rfl,_⟩|⟨_,rfl⟩⟩
  all_goals exact card_pair (f.injective.ne (by decide))

theorem upper (d : Realized W X Y) (sub : W ⊆ B) : rank B (X ∪ Y) ≤ 3 :=
  d.witness.joint_upper d.symm.witness sub d.pair

theorem triple (d : Realized W X Y) (sub : W ⊆ B)
    (s : P ⊆ X ∪ Y) (len : P.card = 3) : rank B P = rank B (X ∪ Y) :=
  d.witness.triple d.symm.witness sub d.pair d.symm.pair s len

end Realized
end JSP621.Exterior
