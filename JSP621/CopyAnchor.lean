module
public import JSP621.CopyMap

/-! Bring an arbitrary shared edge to a standard edge by a permutation
of columns and rows of F or a rotation of Q. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Obstruction.Overlap
variable {α : Type*} [DecidableEq α] {A : System α} {T : Finset α}

private def autos : Finset (List ℕ) :=
  {[0,1,2,3,4,5,6,7],[2,3,4,5,0,1,6,7],[4,5,0,1,2,3,6,7],
   [1,0,3,2,5,4,6,7],[1,2,3,4,5,0,7,6],[3,4,5,0,1,2,7,6],[5,0,1,2,3,4,7,6]}

private theorem anchors : ∀ S ∈ ({five,six} : Finset (System ℕ)), ∀ t ∈ S,
    ∃ v ∈ autos, (∀ i ∈ S.biUnion id, ∀ j ∈ S.biUnion id, vertex v i = vertex v j → i = j) ∧
      S.image (image (vertex v)) = S ∧ ∃ r ∈ S,
      ((S = five ∧ r ∈ ({spoke,row} : Finset (Finset ℕ))) ∨ (S = six ∧ r = spoke)) ∧
      r.image (vertex v) = t := by decide +kernel

theorem Copy.anchor (a : Copy A) (ht : T ∈ A) :
    ∃ S ∈ ({five,six} : Finset (System ℕ)), ∃ r ∈ S,
      ((S = five ∧ r ∈ ({spoke,row} : Finset (Finset ℕ))) ∨ (S = six ∧ r = spoke)) ∧
      ∃ g : ℕ → α, Label S A g ∧ r.image g = T := by
  obtain ⟨S,hS,g,d⟩ := a
  rw [← d.eq] at ht
  obtain ⟨t,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨v,-,inj,eq,r,hr,form,im⟩ := anchors S hS t hs
  have auto : Label S S (vertex v) := ⟨fun i hi j hj => inj i hi j hj,eq⟩
  exact ⟨S,hS,r,hr,form,g ∘ vertex v,auto.comp d,by rw [← image_image,im]⟩

end JSP621.Score
