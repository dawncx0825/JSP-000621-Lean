module
public import JSP621.FirstQ
public import JSP621.MarkExists

/-! A centered expansion for an arbitrary essential demand. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α}

def row (g : Fin 6 → α) := ({0,1,2} : Finset (Fin 6)).image g
def T (g : Fin 6 → α) := ({3,4,5} : Finset (Fin 6)).image g
def grid : System (Fin 6) := {{2,0,1},{0,3,4},{1,3,5}}
def R (g : Fin 6 → α) := grid.image (Finset.image g)
def old (g : Fin 6 → α) (G : System α) := insert (T g) G
def swap (g : Fin 6 → α) (G : System α) := R g ∪ G

theorem cardRow (hg : Function.Injective g) : (row g).card = 3 := by
  rw [row,card_image_of_injective _ hg]; decide
theorem cardT (hg : Function.Injective g) : (T g).card = 3 := by
  rw [T,card_image_of_injective _ hg]; decide
theorem cardR (hg : Function.Injective g) : (R g).card = 3 := by
  rw [R,card_image_of_injective _ (image_injective hg)]; decide
theorem disjoint (hg : Function.Injective g) : Disjoint (row g) (T g) := by
  rw [row,T,disjoint_iff_inter_eq_empty,← image_inter _ _ hg,
    show (({0,1,2} ∩ {3,4,5}) : Finset (Fin 6)) = ∅ by decide,image_empty]
theorem support (g : Fin 6 → α) : verts (R g) = row g ∪ (T g) := by
  have eq : grid.biUnion id = ({0,1,2} ∪ {3,4,5} : Finset (Fin 6)) := by decide
  rw [row,T,← image_union,← eq]
  ext z
  rw [in_verts_iff]
  simp only [R,mem_image,mem_biUnion,id_eq]
  aesop
theorem layout (g : Fin 6 → α) :
    R g = {{g 2,g 0,g 1},{g 0,g 3,g 4},{g 1,g 3,g 5}} := by
  simp only [R,grid,image_insert,image_singleton]
theorem swap_eq (g : Fin 6 → α) (G : System α) :
    swap g G = Leaf.swap G {g 0,g 3,g 4} {g 1,g 3,g 5} (g 0) (g 1) (g 2) := by
  simp only [swap,layout,Leaf.swap,insert_union,singleton_union]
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
  rw [layout,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact ⟨g 0,by simp [row]⟩
  · exact ⟨g 0,by simp [row]⟩
  exact ⟨g 1,by simp [row]⟩

variable {G : System α}

theorem data (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (_hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    Leaf.Data G {g 0,g 3,g 4} {g 1,g 3,g 5} (g 0) (g 1) (g 2) := by
  have one : ∀ i j : Fin 6, i ≠ j → g i ≠ g j := fun _ _ h e => h (hg e)
  have fresh : Disjoint (verts G) {g 2,g 0,g 1} := by
    rw [show ({g 2,g 0,g 1} : Finset α) = row g by
      simp only [row,image_insert,image_singleton]
      ext p; simp only [mem_insert,mem_singleton];tauto]
    exact hd.symm


  have th : g 3 ∉ ({g 2,g 0,g 1} : Finset α) := by simp [hg.eq_iff]
  have fu : g 4 ∉ ({g 2,g 0,g 1} : Finset α) := by simp [hg.eq_iff]
  have fv : g 5 ∉ ({g 2,g 0,g 1} : Finset α) := by simp [hg.eq_iff]
  refine ⟨one 0 1 (by decide),one 2 0 (by decide),one 2 1 (by decide),fresh,?_,?_,?_⟩
  · ext p
    simp only [mem_inter,mem_insert,mem_singleton] at th fu ⊢
    grind
  · ext p
    simp only [mem_inter,mem_insert,mem_singleton] at th fv ⊢
    grind
  intro p hp av
  have nn := disjoint_left.mp fresh (Score.available_mem av)
  have pt : p ∈ T g := by
    simp only [T,image_insert,image_singleton,mem_insert,mem_singleton,mem_union] at hp nn ⊢
    tauto
  obtain ⟨U,hu,pu⟩ := av
  have hit : IsTransversal (old g G) U := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨p,mem_inter.mpr ⟨pt,pu⟩⟩
    exact hu.1 _ he
  have low := cr _ (show T g ∈ old g G from mem_insert_self _ _)
  rw [old,erase_insert nt] at low
  exact low.not_ge ((tau_le_card hit).trans hu.2.le)

end JSP621.Crown
