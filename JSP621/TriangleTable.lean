module
public import JSP621.GridTable
public import JSP621.Insertion

/-! No F, Q or block can meet three fresh vertices when every
edge contains either none or exactly two of those vertices. -/
@[expose] public section
namespace JSP621.Triangle
open E757 PA757 Finset Block
variable {α : Type*} [DecidableEq α]

def traces (C : System α) (U : Finset α) : Prop :=
  U.card ≤ 3 ∧ ∀ e ∈ C, (e ∩ U).card = 0 ∨ (e ∩ U).card = 2

instance (C : System α) (U : Finset α) : Decidable (traces C U) := by
  unfold traces;infer_instance

open JSP621.Gadget

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192

theorem sp_test : ∀ U ∈ (univ : Finset (Fin 7)).powerset, traces sp U → U = ∅ := by
  decide +kernel

theorem cy_test : ∀ U ∈ (univ : Finset (Fin 8)).powerset, traces cy U → U = ∅ := by
  decide +kernel

theorem block_test : ∀ k : Fin 3, ∀ U ∈ (ends ∪ interior).powerset,
    traces (base k) U → U = ∅ := by
  decide +kernel

variable {β : Type*} [DecidableEq β] {L : Finset β} {p : β → α}
  {C : System β} {D H : System α} {U : Finset α}

theorem transfer_test (hp : Set.InjOn p ↑L) (sub : ∀ e ∈ C, e ⊆ L)
    (test : ∀ X ∈ L.powerset, traces C X → X = ∅)
    (lifted : ∀ e ∈ C, e.image p ∈ D) (tr : traces D U)
    (old : ∀ a ∈ D, (a ∩ U).card = 0 → a ∈ H) :
    ∀ e ∈ C, e.image p ∈ H := by
  let X := L.filter (fun x => p x ∈ U)
  have cnt : ∀ e ∈ C, (e ∩ X).card = (e.image p ∩ U).card := by
    intro e he
    have eq : (e ∩ X).image p = e.image p ∩ U := by
      ext y
      simp only [mem_image,mem_inter,X,mem_filter]
      constructor
      · rintro ⟨x,⟨hx,_,hu⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,hu⟩
      rintro ⟨⟨x,hx,rfl⟩,hu⟩
      exact ⟨x,⟨hx,sub _ he hx,hu⟩,rfl⟩
    rw [← eq,card_image_of_injOn (hp.mono (show ↑(e ∩ X) ⊆ (L : Set β) from
      fun _ h => sub _ he (mem_inter.mp h).1))]
  have hx : traces C X := by
    have le : X.image p ⊆ U := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have bd := (card_le_card le).trans tr.1
    rw [card_image_of_injOn (hp.mono (coe_subset.mpr (filter_subset _ _)))] at bd
    refine ⟨bd,fun e he => ?_⟩
    rw [cnt _ he]
    exact tr.2 _ (lifted _ he)
  have emp := test X (mem_powerset.mpr (filter_subset _ _)) hx
  intro e he
  apply old _ (lifted _ he)
  rw [← cnt _ he,emp,inter_empty,card_empty]

