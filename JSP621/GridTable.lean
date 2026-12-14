module
public import JSP621.ScoreTransfer
public import JSP621.Insertion

/-! A forbidden-pattern test for a matching of links between two triples.
Edges meeting the fresh set do so in two or three points. Edges of
the same positive intersection size are pairwise disjoint. -/
@[expose] public section
namespace JSP621.Gadget
open E757 PA757 Finset Block
variable {α : Type*} [DecidableEq α]

def traces (C : System α) (U : Finset α) : Prop :=
  (∀ e ∈ C, (e ∩ U).card ≠ 1) ∧
  ∀ e ∈ C, 0 < (e ∩ U).card → ∀ f ∈ C,
    (e ∩ U).card = (f ∩ U).card → e = f ∨ (e ∩ f).card = 0

instance (C : System α) (U : Finset α) : Decidable (traces C U) := by
  unfold traces; infer_instance

def sp : System (Fin 7) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}
def cy : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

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
    refine ⟨fun e he => by rw [cnt _ he];exact tr.1 _ (lifted _ he),?_⟩
    intro e he pos f hf eq
    rw [cnt _ he] at pos
    rw [cnt _ he,cnt _ hf] at eq
    rcases tr.2 _ (lifted _ he) pos _ (lifted _ hf) eq with h|h
    · left
      ext x
      constructor
      · intro xe
        obtain ⟨y,yf,hy⟩ := mem_image.mp (h ▸ mem_image_of_mem p xe : p x ∈ f.image p)
        exact hp (sub _ hf yf) (sub _ he xe) hy ▸ yf
      intro xf
      obtain ⟨y,ye,hy⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem p xf : p x ∈ e.image p)
      exact hp (sub _ he ye) (sub _ hf xf) hy ▸ ye
    right
    by_contra! n
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    exact (card_pos.mpr ⟨p x,mem_inter.mpr ⟨mem_image_of_mem p (mem_inter.mp hx).1,
      mem_image_of_mem p (mem_inter.mp hx).2⟩⟩).ne' h
  have emp := test X (mem_powerset.mpr (filter_subset _ _)) hx
  intro e he
  apply old _ (lifted _ he)
  rw [← cnt _ he,emp,inter_empty,card_empty]

end JSP621.Gadget
