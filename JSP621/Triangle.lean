module
public import JSP621.MixHard
/-! A subdivision increasing the sparse count by one. -/
@[expose] public section
namespace JSP621.Triangle
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α}

def row (g : Fin 6 → α) := ({0,1,2} : Finset (Fin 6)).image g
def tip (g : Fin 6 → α) := ({3,4,5} : Finset (Fin 6)).image g
def grid : System (Fin 6) := {{0,1,3},{1,2,4},{2,0,5}}
def R (g : Fin 6 → α) := grid.image (Finset.image g)
def swap (L : System α) (g : Fin 6 → α) := R g ∪ L.erase (tip g)

theorem cardRow (hg : Function.Injective g) : (row g).card = 3 := by
  rw [row,card_image_of_injective _ hg]; decide
theorem cardTip (hg : Function.Injective g) : (tip g).card = 3 := by
  rw [tip,card_image_of_injective _ hg]; decide
theorem cardR (hg : Function.Injective g) : (R g).card = 3 := by
  rw [R,card_image_of_injective _ (image_injective hg)]; decide
theorem disjoint (hg : Function.Injective g) : Disjoint (row g) (tip g) := by
  rw [row,tip,disjoint_iff_inter_eq_empty,← image_inter _ _ hg,
    show (({0,1,2} ∩ {3,4,5}) : Finset (Fin 6)) = ∅ by decide,image_empty]
theorem support (g : Fin 6 → α) : verts (R g) = row g ∪ tip g := by
  have eq : grid.biUnion id = ({0,1,2} ∪ {3,4,5} : Finset (Fin 6)) := by decide
  rw [row,tip,← image_union,← eq]
  ext z
  rw [in_verts_iff]
  simp only [R,mem_image,mem_biUnion,id_eq]
  aesop
theorem layout (g : Fin 6 → α) : R g = {{g 0,g 1,g 3},{g 1,g 2,g 4},{g 2,g 0,g 5}} := by
  simp only [R,grid,image_insert,image_singleton]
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

end JSP621.Triangle
