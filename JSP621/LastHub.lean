module
public import JSP621.SharedSpecial
public import JSP621.SharedFinal
public import JSP621.SharedCubic
public import JSP621.SharedOnly

/-! In any remaining obstruction the hub has degree exactly four. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α} {g : ℕ → α}

theorem SharedRow.high_hub (d : SharedRow H G A D T g) (sm : SharedInd (insert T G) T) :
    4 ≤ deg (insert T G) (g 6) := by
  have low : 3 ≤ deg (insert T G) (g 6) :=
    d.high (show g 0 ∈ T by rw [d.row];simp) (d.sub d.spokes.1) (by simp) (by simp)
  by_contra! hi
  have hub : deg (insert T G) (g 6) = 3 := by omega
  apply d.not_cubic
  intro x hx
  rw [←d.label.support] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have tab : ∀ i ∈ verts five, i = 6 ∨ i ∈ ({1,3,5} : Finset ℕ) ∨ i ∈ ({0,2,4} : Finset ℕ) := by
    decide
  rcases tab _ hi with rfl | odd | even
  · exact hub
  · exact d.p_cubic sm hub i odd
  exact (d.degrees _ (by rw [d.row];simp at even ⊢;grind)).2.2

theorem four_hub_of_failure (neg : ¬ Erdos757.Target) :
    ∃ (H G A D : System ℝ), ∃ T g, SharedRow H G A D T g ∧
      SharedInd (insert T G) T ∧ deg (insert T G) (g 6) = 4 := by
  obtain ⟨H,G,A,D,T,g,d,up⟩ := shared_of_failure neg
  have sm := d.induction
  exact ⟨H,G,A,D,T,g,d,sm,le_antisymm (up _ (verts_mono d.sub d.hub.1) d.hub.2)
    (d.high_hub sm)⟩

end JSP621.Score
