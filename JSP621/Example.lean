module

public import JSP621.ExampleData
public import JSP621.TwoBlocks

/-! The barrier example as a union of two labeled blocks. Arbitrary
injective maps of its 14 labels into an ambient type are allowed. -/

@[expose] public section

namespace JSP621.Example14

open E757 Finset
set_option maxHeartbeats 1800000

variable {α : Type*} [DecidableEq α] {g : ℕ → α}

def copy (g : ℕ → α) : Finset (Finset α) := H.image (Finset.image g)

theorem edge_subset {e : Finset ℕ} (he : e ∈ H) : e ⊆ V := by
  rw [← structure_check.1]
  exact fun _ hi => mem_biUnion.mpr ⟨e,he,hi⟩

theorem verts_image {ι : Type*} [DecidableEq ι] (f : ι → α) (D : Finset (Finset ι)) :
    verts (D.image (Finset.image f)) = (verts D).image f := by
  ext x
  constructor
  · intro h
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_verts_of_mem hd hi)
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
    exact mem_verts_of_mem (mem_image_of_mem _ hd) (mem_image_of_mem _ hi)

theorem support (g : ℕ → α) : verts (copy g) = V.image g := by
  rw [copy, verts_image, show verts H = V from structure_check.1]

theorem order (hg : Set.InjOn g ↑V) : (verts (copy g)).card = 14 := by
  rw [support, card_image_of_injOn hg]
  decide

theorem left_block (g : ℕ → α) :
    Block.edges 0 (g ∘ left) = B.image (Finset.image g) := by
  rw [← left_check.1, image_image]
  unfold Block.edges
  congr 1
  funext e
  exact image_image.symm

theorem right_block (g : ℕ → α) :
    Block.edges 1 (g ∘ right) = (R ∪ A).image (Finset.image g) := by
  rw [← right_check.1, image_image]
  unfold Block.edges
  congr 1
  funext e
  exact image_image.symm

theorem two_blocks (g : ℕ → α) :
    copy g = Block.edges 0 (g ∘ left) ∪ Block.edges 1 (g ∘ right) := by
  rw [left_block,right_block,copy,H,image_union,union_comm]

theorem inside_left (g : ℕ → α) : Block.inside (g ∘ left) = I.image g := by
  rw [← left_check.2.1,image_image]
  rfl

theorem inside_right (g : ℕ → α) : Block.inside (g ∘ right) = (V \ I).image g := by
  rw [← right_check.2.1,image_image]
  rfl

theorem ends_left (g : ℕ → α) :
    Block.ends.image (g ∘ left) ⊆ Block.inside (g ∘ right) := by
  rw [inside_right, ← image_image, left_check.2.2.1]
  exact image_mono _ (by decide)

theorem ends_right (g : ℕ → α) :
    Block.ends.image (g ∘ right) ⊆ Block.inside (g ∘ left) := by
  rw [inside_left, ← image_image, right_check.2.2.1]
  exact image_mono _ (by decide)

theorem interiors (g : ℕ → α) :
    verts (copy g) = Block.inside (g ∘ left) ∪ Block.inside (g ∘ right) := by
  rw [support,inside_left,inside_right, ← image_union, show I ∪ (V \ I) = V by decide]

private theorem zero_inside (g : ℕ → α) :
    g 0 ∈ Block.inside (g ∘ left) ∪ Block.inside (g ∘ right) := by
  rw [← interiors,support]
  exact mem_image_of_mem _ (by decide)

theorem six_upper (g : ℕ → α) : tau (copy g) ≤ 6 := by
  have ht := (Block.two_block_cover 0 1 (ends_left g) (ends_right g)
    (zero_inside g) (zero_inside g)).choose_spec
  rw [two_blocks]
  exact (tau_le_card ht.2.2.2).trans ht.1

theorem pullback {G : Finset (Finset ℕ)} (hs : G ⊆ H) (hg : Set.InjOn g ↑V)
    {T : Finset α} (ht : IsTransversal (G.image (Finset.image g)) T) :
    ∃ S ⊆ V, S.card ≤ T.card ∧ meets G S ∧ S.image g ⊆ T := by
  let S := V.filter (fun i => g i ∈ T)
  have hsub : S ⊆ V := filter_subset _ _
  have him : S.image g ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  refine ⟨S,hsub,?_,?_,him⟩
  · rw [← card_image_of_injOn (hg.mono (coe_subset.mpr hsub))]
    exact card_le_card him
  intro e he
  obtain ⟨x,hx⟩ := ht _ (mem_image_of_mem (Finset.image g) he)
  obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxe
  exact ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨edge_subset (hs he) hi,hxt⟩⟩⟩

theorem nonempty (g : ℕ → α) : ∀ e ∈ copy g, e.Nonempty := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact (card_pos.mp (show 0 < u.card by rw [structure_check.2.2.1 _ hu]; decide)).image _

theorem tau_eq (hg : Set.InjOn g ↑V) : tau (copy g) = 6 := by
  refine le_antisymm (six_upper g) ?_
  obtain ⟨T,⟨ht,he⟩,-⟩ := exists_tauSet (nonempty g)
  obtain ⟨S,hs,hle,hc,-⟩ := pullback (Subset.refl H) hg ht
  by_contra! hn
  obtain ⟨D,hd,hv,h5⟩ := exists_subsuperset_card_eq hs (show S.card ≤ 5 by omega)
    (by decide)
  apply no_five D (mem_powersetCard.mpr ⟨hv,h5⟩)
  exact isTransversal_mono hd (show IsTransversal H S from hc)

-- This name-only linter unfolds all twelve edges to lint the names hx and hy.
set_option linter.constructorNameAsVariable false in
theorem pair_compatible (hg : Set.InjOn g ↑V) {x y : α}
    (hx : x ∈ verts (copy g)) (hy : y ∈ verts (copy g)) :
    ∃ T : Finset α, IsTauSet (copy g) T ∧ x ∈ T ∧ y ∈ T := by
  have he := tau_eq hg
  rw [interiors] at hx hy
  rw [two_blocks] at he ⊢
  exact (Block.pair_compatible 0 1 (ends_left g) (ends_right g) he.ge hx hy).imp
    (fun _ h => ⟨⟨h.2.2.2,h.1⟩,h.2.1,h.2.2.1⟩)

theorem erase_tau (hg : Set.InjOn g ↑V) {e : Finset α} (he : e ∈ copy g) :
    tau ((copy g).erase e) = 5 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨S,-,h5,hcov⟩ := savings_check u hu
  have hT : IsTransversal ((copy g).erase (u.image g)) (S.image g) := by
    intro f hf
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨i,hi⟩ := hcov _ (mem_erase.mpr ⟨fun eq => hne (congrArg (Finset.image g) eq),hd⟩)
    obtain ⟨hid,his⟩ := mem_inter.mp hi
    exact ⟨g i,mem_inter.mpr ⟨mem_image_of_mem _ hid,mem_image_of_mem _ his⟩⟩
  refine le_antisymm ((tau_le_card hT).trans (card_image_le.trans h5.le)) ?_
  obtain ⟨x,hx⟩ := nonempty g _ (mem_image_of_mem (Finset.image g) hu)
  obtain ⟨T,⟨ht,heq⟩,-⟩ := exists_tauSet (E := (copy g).erase (u.image g))
    (fun _ hf => nonempty g _ (mem_erase.mp hf).2)
  have hm : IsTransversal (copy g) (insert x T) := by
    intro f hf
    by_cases h : f = u.image g
    · subst f
      exact ⟨x,mem_inter.mpr ⟨hx,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) ht f (mem_erase.mpr ⟨h,hf⟩)
  have := (tau_le_card hm).trans (card_insert_le _ _)
  rw [tau_eq hg] at this
  omega

end JSP621.Example14
