module
public import JSP621.FirstQ

/-! The five-edge replacement of a marked triple. The two disjoint
rows guarantee a cost of two even if all three terminals are taken. -/
@[expose] public section
namespace JSP621.Gadget
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : Fin 9 → α}

def A (g : Fin 9 → α) := ({0,1,2} : Finset (Fin 9)).image g
def B (g : Fin 9 → α) := ({3,4,5} : Finset (Fin 9)).image g
def T (g : Fin 9 → α) := ({6,7,8} : Finset (Fin 9)).image g
def V (g : Fin 9 → α) := A g ∪ B g
def grid : System (Fin 9) := {{0,1,2},{3,4,5},{0,3,6},{1,4,7},{2,5,8}}
def R (g : Fin 9 → α) := grid.image (Finset.image g)

theorem cardA (hg : Function.Injective g) : (A g).card = 3 := by
  rw [A,card_image_of_injective _ hg]; decide
theorem cardB (hg : Function.Injective g) : (B g).card = 3 := by
  rw [B,card_image_of_injective _ hg]; decide
theorem cardT (hg : Function.Injective g) : (T g).card = 3 := by
  rw [T,card_image_of_injective _ hg]; decide
theorem cardV (hg : Function.Injective g) : (V g).card = 6 := by
  rw [V,A,B,← image_union,card_image_of_injective _ hg]; decide
theorem cardR (hg : Function.Injective g) : (R g).card = 5 := by
  rw [R,card_image_of_injective _ (image_injective hg)]; decide

theorem support (g : Fin 9 → α) : verts (R g) = V g ∪ T g := by
  have eq : grid.biUnion id = (({0,1,2} ∪ {3,4,5}) ∪ {6,7,8} : Finset (Fin 9)) := by decide
  rw [V,A,B,T,← image_union,← image_union,← eq]
  ext z
  rw [in_verts_iff]
  simp only [R,mem_image,mem_biUnion,id_eq]
  aesop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem linear (hg : Function.Injective g) : IsL3 (R g) := by
  have hc : ∀ e ∈ grid, e.card = 3 := by decide +kernel
  have hl : ∀ e ∈ grid, ∀ f ∈ grid, e ≠ f → (e ∩ f).card ≤ 1 := by decide +kernel
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    rw [card_image_of_injective _ hg]
    exact hc _ hd
  intro e he f hf ne
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
  rw [← image_inter _ _ hg,card_image_of_injective _ hg]
  exact hl d hd t ht (fun h => ne (h ▸ rfl))

theorem disjoint (hg : Function.Injective g) : Disjoint (V g) (T g) := by
  rw [V,A,B,T,← image_union,disjoint_iff_inter_eq_empty,← image_inter _ _ hg]
  rw [show (({0,1,2} ∪ {3,4,5}) ∩ {6,7,8} : Finset (Fin 9)) = ∅ by decide,image_empty]

theorem rows (g : Fin 9 → α) : A g ∈ R g ∧ B g ∈ R g :=
  ⟨mem_image_of_mem _ (by decide : ({0,1,2} : Finset (Fin 9)) ∈ grid),
   mem_image_of_mem _ (by decide : ({3,4,5} : Finset (Fin 9)) ∈ grid)⟩

end JSP621.Gadget
