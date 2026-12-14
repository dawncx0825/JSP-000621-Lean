module
public import JSP621.Crown
public import JSP621.Hinge

/-! Label the fresh row and the prescribed old points of a marked
triple expansion. -/
@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {h b c u : α} {X : Finset α}

theorem Crown.label (nX : X.card = 3) (dis : Disjoint X {h,b,c})
    (bc : b ≠ c) (hb : h ≠ b) (hc : h ≠ c) :
    ∃ g : Fin 6 → α, Function.Injective g ∧ row g = X ∧ T g = {h,b,c} ∧
      g 3 = h ∧ g 4 = b ∧ g 5 = c := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp nX
  have nx := disjoint_left.mp dis (show x ∈ ({x,y,z} : Finset α) by simp)
  have ny := disjoint_left.mp dis (show y ∈ ({x,y,z} : Finset α) by simp)
  have nz := disjoint_left.mp dis (show z ∈ ({x,y,z} : Finset α) by simp)
  simp only [mem_insert,mem_singleton,not_or] at nx ny nz
  refine ⟨![x,y,z,h,b,c],?_,by simp [Crown.row],by simp [Crown.T],rfl,rfl,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind only

theorem Hinge.label (nX : X.card = 3) (dis : Disjoint X {h,b,c,u})
    (bc : b ≠ c) (hb : h ≠ b) (hc : h ≠ c) (uh : u ≠ h) (ub : u ≠ b) (uc : u ≠ c) :
    ∃ g : Fin 7 → α, Function.Injective g ∧ row g = X ∧ T g = {h,b,c} ∧ E g = {h,b,u} ∧
      g 3 = h ∧ g 4 = b ∧ g 5 = c := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp nX
  have nx := disjoint_left.mp dis (show x ∈ ({x,y,z} : Finset α) by simp)
  have ny := disjoint_left.mp dis (show y ∈ ({x,y,z} : Finset α) by simp)
  have nz := disjoint_left.mp dis (show z ∈ ({x,y,z} : Finset α) by simp)
  simp only [mem_insert,mem_singleton,not_or] at nx ny nz
  refine ⟨![x,y,z,h,b,c,u],?_,by simp [Hinge.row],by simp [Hinge.T],by simp [Hinge.E],
    rfl,rfl,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind only

end JSP621
