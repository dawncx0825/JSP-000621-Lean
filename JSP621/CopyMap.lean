module
public import JSP621.OverlapReduction
public import JSP621.TerminalCircuit

/-! Relabeling a finite system. Injectivity is required only on its
support, so unused labels require no extra elements of the ambient type. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {A D : System α} {B E : System β} {C : System γ} {g : α → β} {f : β → γ}
  {e r : Finset α} {i : α}

structure Label (A : System α) (B : System β) (g : α → β) : Prop where
  inj : Set.InjOn g ↑(verts A)
  eq : A.image (image g) = B

namespace Label

theorem support (d : Label A B g) : (verts A).image g = verts B := by
  rw [← d.eq]
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨e,he,ie⟩ := in_verts_iff.mp hi
    exact mem_verts_of_mem (mem_image_of_mem (image g) he) (mem_image_of_mem g ie)
  intro h
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp h
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (mem_verts_of_mem hd hi)

theorem vertex (d : Label A B g) (hi : i ∈ verts A) : g i ∈ verts B :=
  d.support ▸ mem_image_of_mem g hi

theorem edge (d : Label A B g) (he : e ∈ A) : e.image g ∈ B :=
  d.eq ▸ mem_image_of_mem _ he

theorem edge_inj (d : Label A B g) : Set.InjOn (image g) ↑A := by
  intro r hr e he eq
  apply coe_injective
  exact (d.inj.image_eq_image_iff (fun _ hi => mem_verts_of_mem hr hi)
    (fun _ hi => mem_verts_of_mem he hi)).mp (by rw [← coe_image,← coe_image,eq])

theorem on_edge (d : Label A B g) (he : e ∈ A) : Set.InjOn g ↑e :=
  d.inj.mono (fun _ hi => mem_verts_of_mem he hi)

theorem card (d : Label A B g) : A.card = B.card := by
  rw [← d.eq,card_image_of_injOn d.edge_inj]

theorem points (d : Label A B g) : (verts A).card = (verts B).card := by
  rw [← d.support,card_image_of_injOn d.inj]

theorem degree (d : Label A B g) (hi : i ∈ verts A) : deg A i = deg B (g i) := by
  have eq : (A.filter (i ∈ ·)).image (image g) = B.filter (g i ∈ ·) := by
    ext r
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨he,ie⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨d.edge he,mem_image_of_mem _ ie⟩
    intro h
    obtain ⟨hr,ir⟩ := mem_filter.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp (d.eq.symm ▸ hr : r ∈ A.image (image g))
    obtain ⟨j,hj,eq⟩ := mem_image.mp ir
    exact mem_image_of_mem _ (mem_filter.mpr ⟨he,d.inj (mem_verts_of_mem he hj) hi eq ▸ hj⟩)
  unfold deg
  rw [← eq,card_image_of_injOn (d.edge_inj.mono (coe_subset.mpr (filter_subset _ _)))]

theorem sub (d : Label A B g) (s : D ⊆ A) : Label D (D.image (image g)) g :=
  ⟨d.inj.mono (coe_subset.mpr (verts_mono s)),rfl⟩

theorem pull (d : Label A B g) (s : E ⊆ B) : ∃ D ⊆ A, Label D E g := by
  let D := A.filter (fun e => e.image g ∈ E)
  have sd : D ⊆ A := filter_subset _ _
  refine ⟨D,sd,(d.sub sd).inj,Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp he).2
  intro r hr
  have h := s hr
  rw [← d.eq] at h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨he,hr⟩)

theorem comp (d : Label A B g) (h : Label B C f) : Label A C (f ∘ g) := by
  refine ⟨h.inj.comp d.inj (fun _ hi => d.vertex hi),?_⟩
  have eq : image (f ∘ g) = image f ∘ image g := by
    funext s
    exact (image_image ..).symm
  rw [eq,← image_image,d.eq,h.eq]

theorem linear (d : Label A B g) (hl : IsL3 B) : IsL3 A := by
  constructor
  · intro r hr
    simpa only [card_image_of_injOn (d.on_edge hr)] using hl.card3 _ (d.edge hr)
  intro e he r hr ne
  have one := hl.linear _ (d.edge he) _ (d.edge hr) (fun eq => ne (d.edge_inj he hr eq))
  exact card_le_one_iff.mpr fun hi hj => (d.on_edge he) (mem_inter.mp hi).1
    (mem_inter.mp hj).1 (card_le_one_iff.mp one
      (mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hi).1,mem_image_of_mem _ (mem_inter.mp hi).2⟩)
      (mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hj).1,mem_image_of_mem _ (mem_inter.mp hj).2⟩))

end Label

def Copy (D : System α) : Prop :=
  ∃ A ∈ ({five,six} : Finset (System ℕ)), ∃ g : ℕ → α, Label A D g

end JSP621.Score
