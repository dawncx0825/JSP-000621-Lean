module
public import JSP621.P3Finish

/-! Apply the two-arm bound using only induction on the inserted family. -/
@[expose] public section
namespace JSP621.Score.P3Arm
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G : System α} {x a : α} {f j : Finset α}

theorem impossible_at (d : P3Arm H G f j x a) (h : EssentialHost H x)
    (ih : ∀ C ⊆ insert f (insert j G), Critical C → Connected C → Core unitCost H C) : False := by
  apply d.impossible_local h.toEssentialStage h.rob _ ih
  intro C cg cc co
  have ss : C ⊆ del H {x} := by
    intro e he
    exact mem_filter.mpr ⟨d.sub (cg he),disjoint_singleton_right.mpr
      (fun xe => d.fresh (mem_verts_of_mem (cg he) xe))⟩
  obtain ⟨c,sh,_⟩ := h.sharp (mem_verts_of_mem d.first d.xf) ss cc co
  exact ⟨c,sh⟩

end JSP621.Score.P3Arm
