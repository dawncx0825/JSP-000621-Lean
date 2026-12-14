module
public import JSP621.FirstQ

/-! Local replacement of two triples sharing a pair. The marked
triple is hbc, the old ordinary triple is hbu. Labels 0,1,2 are
fresh points x,y,z and the remaining labels stand for h,b,c,u. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α}

def row (g : Fin 7 → α) := ({0,1,2} : Finset (Fin 7)).image g
def T (g : Fin 7 → α) := ({3,4,5} : Finset (Fin 7)).image g
def E (g : Fin 7 → α) := ({3,4,6} : Finset (Fin 7)).image g
def grid : System (Fin 7) := {{0,1,2},{3,4,0},{4,5,1},{3,6,2}}
def R (g : Fin 7 → α) := grid.image (Finset.image g)
def old (g : Fin 7 → α) (G : System α) := insert (T g) (insert (E g) G)
def swap (g : Fin 7 → α) (G : System α) := R g ∪ G

theorem cardRow (hg : Function.Injective g) : (row g).card = 3 := by
  rw [row,card_image_of_injective _ hg]; decide
theorem cardT (hg : Function.Injective g) : (T g).card = 3 := by
  rw [T,card_image_of_injective _ hg]; decide
theorem cardE (hg : Function.Injective g) : (E g).card = 3 := by
  rw [E,card_image_of_injective _ hg]; decide
theorem cardR (hg : Function.Injective g) : (R g).card = 4 := by
  rw [R,card_image_of_injective _ (image_injective hg)]; decide
theorem ne (hg : Function.Injective g) : T g ≠ E g :=
  fun eq => (by decide : ({3,4,5} : Finset (Fin 7)) ≠ {3,4,6}) (image_injective hg eq)
theorem disjoint (hg : Function.Injective g) : Disjoint (row g) (T g ∪ E g) := by
  rw [row,T,E,← image_union,disjoint_iff_inter_eq_empty,← image_inter _ _ hg,
    show (({0,1,2} ∩ ({3,4,5} ∪ {3,4,6})) : Finset (Fin 7)) = ∅ by decide,image_empty]
theorem support (g : Fin 7 → α) : verts (R g) = row g ∪ (T g ∪ E g) := by
  have eq : grid.biUnion id = ({0,1,2} ∪ ({3,4,5} ∪ {3,4,6}) : Finset (Fin 7)) := by decide
  rw [row,T,E,← image_union,← image_union,← eq]
  ext z
  rw [in_verts_iff]
  simp only [R,mem_image,mem_biUnion,id_eq]
  aesop
theorem layout (g : Fin 7 → α) :
    R g = {row g,{g 3,g 4,g 0},{g 4,g 5,g 1},{g 3,g 6,g 2}} := by
  simp only [R,grid,row,image_insert,image_singleton]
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

theorem touches {e : Finset α} (he : e ∈ R g) : (e ∩ row g).Nonempty := by
  rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨g 0,by simp [row]⟩
  · exact ⟨g 0,by simp [row]⟩
  · exact ⟨g 1,by simp [row]⟩
  exact ⟨g 2,by simp [row]⟩
end JSP621.Hinge
