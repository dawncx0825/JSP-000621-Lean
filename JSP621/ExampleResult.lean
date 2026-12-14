module

public import JSP621.ExampleExterior
public import JSP621.ExampleCount

/-! Consolidated interface to the 14-point equality example. -/

@[expose] public section
namespace JSP621.Example14

open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : ℕ → α}

omit [DecidableEq α] in
theorem left_injective (hg : Set.InjOn g ↑V) :
    Set.InjOn (g ∘ left) ↑(Block.ends ∪ Block.interior) := by
  have hm : ∀ i ∈ Block.ends ∪ Block.interior, left i ∈ V := by decide +kernel
  intro i hi j hj heq
  exact left_check.2.2.2 i hi j hj (hg (hm i hi) (hm j hj) heq)

omit [DecidableEq α] in
theorem right_injective (hg : Set.InjOn g ↑V) :
    Set.InjOn (g ∘ right) ↑(Block.ends ∪ Block.interior) := by
  have hm : ∀ i ∈ Block.ends ∪ Block.interior, right i ∈ V := by decide +kernel
  intro i hi j hj heq
  exact right_check.2.2.2 i hi j hj (hg (hm i hi) (hm j hj) heq)

theorem disjoint_interiors (hg : Set.InjOn g ↑V) :
    Disjoint (Block.inside (g ∘ left)) (Block.inside (g ∘ right)) := by
  rw [inside_left,inside_right,image_sdiff_of_injOn hg (by decide)]
  exact disjoint_sdiff_self_right

set_option maxHeartbeats 1600000 in
theorem equality_case (hg : Set.InjOn g ↑V) :
    ClassQ (copy g) ∧ (verts (copy g)).card = 14 ∧ (copy g).card = 12 ∧
    tau (copy g) = 6 ∧ Critical (copy g) ∧
    (∀ {x y : α}, x ∈ verts (copy g) → y ∈ verts (copy g) →
       ∃ T, IsTauSet (copy g) T ∧ x ∈ T ∧ y ∈ T) ∧
    9 * tau (copy g) + 2 = 4 * (verts (copy g)).card :=
  ⟨classQ hg,order hg,edge_count hg,tau_eq hg,critical hg,
    @pair_compatible α _ g hg,tight hg⟩

theorem barrier_after_deletion (hg : Set.InjOn g ↑V) :
    (Block.contacts (copy g) 0 (g ∘ left)).card = 2 ∧
    tau (copy g) = tau (del (copy g) (Block.inside (g ∘ left))) + 4 ∧
    (∃! T : Finset α, T ⊆ verts (del (copy g) (Block.inside (g ∘ left))) ∧ T.card = 3 ∧
      (∀ x ∈ T, ¬ Available (del (copy g) (Block.inside (g ∘ left))) x) ∧
      IsL3 (insert T (del (copy g) (Block.inside (g ∘ left)))) ∧
      Sparse (insert T (del (copy g) (Block.inside (g ∘ left)))) ∧
      ¬ F7Free (insert T (del (copy g) (Block.inside (g ∘ left))))) := by
  rw [delete hg,tau_eq hg,residual_tau hg]
  exact ⟨contacts hg,rfl,barrier hg⟩

end JSP621.Example14
