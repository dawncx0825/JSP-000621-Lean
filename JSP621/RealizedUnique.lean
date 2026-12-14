module
public import JSP621.Realized

/-! Reconstruct the opposite terminal pair from the row family
and either pair. Degree-one points identify the outer terminals.
In Q the remaining one also lies on the row avoiding the given pair. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {W W' B : Family α} {X Y P Z : Finset α}

namespace Realized
private def touched (W : Family α) (P : Finset α) :=
  W.filter fun e => (e ∩ P).Nonempty

private def leaves (W : Family α) :=
  (support W).filter fun x => (touched W {x}).card = 1

private def opposite (W : Family α) (P : Finset α) :=
  (support W \ P).filter fun v =>
    v ∈ leaves W ∨
    (P ⊆ leaves W ∧ P ⊆ support (touched W {v})) ∨
    (W.card = 4 ∧ v ∈ support (W \ touched W P) ∧
      v ∈ support (touched W (P ∩ leaves W)))

set_option maxHeartbeats 800000 in
private theorem decode :
    opposite FRows {0,1} = {2,3} ∧ opposite FRows {2,3} = {0,1} ∧
    opposite QRows {0,1} = {2,3} ∧ opposite QRows {2,3} = {0,1} := by
  decide +kernel

private theorem touched_map (f : α ↪ β) (W : Family α) (P : Finset α) :
    touched (W.map (rowEmbedding f)) (P.map f) = (touched W P).map (rowEmbedding f) := by
  rw [touched,filter_map,touched]
  apply congrArg (Finset.map _)
  apply filter_congr
  intro e _
  change (e.map f ∩ P.map f).Nonempty ↔ _
  rw [← map_inter,map_nonempty]

private theorem leaves_map (f : α ↪ β) (W : Family α) :
    leaves (W.map (rowEmbedding f)) = (leaves W).map f := by
  rw [leaves,support_map,filter_map,leaves]
  apply congrArg (Finset.map _)
  apply filter_congr
  intro x _
  simp only [Function.comp_apply,← map_singleton,touched_map,card_map]

private theorem opposite_map (f : α ↪ β) (W : Family α) (P : Finset α) :
    opposite (W.map (rowEmbedding f)) (P.map f) = (opposite W P).map f := by
  rw [opposite,support_map,← Finset.map_sdiff,filter_map,opposite]
  apply congrArg (Finset.map _)
  apply filter_congr
  intro v _
  simp only [Function.comp_apply,leaves_map,← map_singleton,← map_inter,touched_map,
    ← Finset.map_sdiff,support_map,mem_map',map_subset_map,card_map]

private theorem reconstruct (d : Realized W X Y) : opposite W X = Y := by
  rcases d with ⟨f,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨f,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simpa only [map_insert,map_singleton,decode.1] using opposite_map f FRows {0,1}
  · simpa only [map_insert,map_singleton,decode.2.1] using opposite_map f FRows {2,3}
  · simpa only [map_insert,map_singleton,decode.2.2.1] using opposite_map f QRows {0,1}
  simpa only [map_insert,map_singleton,decode.2.2.2] using opposite_map f QRows {2,3}

theorem unique (d : Realized W X Y) (d' : Realized W X Z) : Y = Z :=
  d.reconstruct.symm.trans d'.reconstruct

theorem different (d : Realized W X P) (d' : Realized W' Y P) (ne : X ≠ Y) : W ≠ W' := by
  rintro rfl
  exact ne (d.symm.unique d'.symm)

theorem generate (d : Realized W X P) (d' : Realized W' Y P) (ne : X ≠ Y)
    (s : W ⊆ B) (s' : W' ⊆ B) (x : X ⊆ Z) (y : Y ⊆ Z) : rank B (Z ∪ P) = rank B Z :=
  two_witness_rank d.witness d'.witness s s' (d.different d' ne) x y

end Realized
end JSP621.Exterior
