module
public import JSP621.FivePairTable
public import JSP621.FiveBudget
public import JSP621.MergeScore

/-! Lift an occurrence through the identification in §11.1.
Linearity of the old triples and cardinality of their images suffice
for the label map to be one-to-one on the original edges. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {C : System α} {x y : α} {a : Occ α}

theorem model_inj (hc : IsL3 C) (hn : IsL3 (merged C x y)) :
    Set.InjOn (Finset.image (send x y)) ↑C := by
  intro e he f hf eq
  by_contra ne
  have low := hc.linear e he f hf ne
  have sub : (e.image (send x y)).erase x ⊆ e ∩ f := by
    intro z hz
    obtain ⟨n,h⟩ := mem_erase.mp hz
    exact mem_inter.mpr ⟨original_mem n h,original_mem n (eq ▸ h)⟩
  have := card_le_card sub
  have := hn.card3 _ (mem_image_of_mem (Finset.image (send x y)) (show e ∈ C from he))
  by_cases hit : x ∈ e.image (send x y)
  · have := card_erase_of_mem hit
    omega
  rw [erase_eq_of_notMem hit] at sub
  exact (by have := card_le_card sub;omega)

/-- Choose a single preimage for every vertex of a block. -/
theorem model_labels (hc : IsL3 C) (hn : IsL3 (merged C x y))
    (hx : x ∈ verts C) (ne : x ≠ y)
    (ha : Valid (merged C x y) (merged C x y) a) (hout : x ∉ a.2) :
    ∃ σ : α → α, (∀ z ∈ verts (merged C x y), send x y (σ z) = z) ∧
      (∀ z ∈ a.2, σ z = z) ∧
      ∀ e ∈ C, e.image (send x y) ∈ a.1 → (e.image (send x y)).image σ = e := by
  classical
  let R := ∃ f ∈ C, f.image (send x y) ∈ a.1 ∧ y ∈ f
  let σ := fun z => if z = x ∧ R then y else z
  refine ⟨σ,?_,?_,?_⟩
  · intro z hz
    rw [support hx ne] at hz
    have hy := (mem_erase.mp hz).1
    unfold σ
    split
    · rename_i h
      simp [send,h.1]
    simp [send,hy]
  · intro z hz
    have h : z ≠ x := fun h => hout (h ▸ hz)
    simp [σ,h]
  intro e he hb
  have inv : ∀ z ∈ e, σ (send x y z) = z := by
    intro z hz
    by_cases hy : z = y
    · have hr : R := ⟨e,he,hb,hy ▸ hz⟩
      simp [σ,send,hy,hr]
    by_cases hx' : z = x
    · have hex : x ∈ e := hx' ▸ hz
      have hix : x ∈ e.image (send x y) :=
        mem_image.mpr ⟨x,hex,by simp [send,ne]⟩
      have low := ha.end_one (mem_sdiff.mpr ⟨mem_verts_of_mem hb hix,hout⟩)
      have hno : ¬ R := by
        rintro ⟨f,hf,hbf,hyf⟩
        have hfx : x ∈ f.image (send x y) := mem_image.mpr ⟨y,hyf,by simp [send]⟩
        have hsame := card_le_one.mp low _ (mem_filter.mpr ⟨hb,hix⟩) _
          (mem_filter.mpr ⟨hbf,hfx⟩)
        have hef : e = f := model_inj hc hn he hf hsame
        have h3 : (e.image (send x y)).card = e.card :=
          (hn.card3 _ (mem_image_of_mem _ he)).trans (hc.card3 _ he).symm
        exact ne ((card_image_iff.mp h3) hex (hef.symm ▸ hyf)
          (by simp [send,ne]))
      simp [σ,send,hy,hno]
    simp [σ,send,hy,hx']
  rw [image_image]
  exact (image_congr (g := id) inv).trans image_id

/-- Recover the occurrence, with the same interior and an exact
description of the preimage of its base. -/
theorem model_occ (hc : IsL3 C) (hn : IsL3 (merged C x y))
    (hx : x ∈ verts C) (ne : x ≠ y)
    (ha : Valid (merged C x y) (merged C x y) a) (hout : x ∉ a.2) :
    ∃ B, Valid C C (B,a.2) ∧ ∀ e ∈ C, e.image (send x y) ∈ a.1 → e ∈ B := by
  obtain ⟨σ,hσ,fixσ,back⟩ := model_labels hc hn hx ne ha hout
  have hs : a.1.image (image σ) ⊆ C := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨c,hc',rfl⟩ := mem_image.mp (ha.2.1 hb)
    rw [back _ hc' hb]
    exact hc'
  refine ⟨a.1.image (image σ),⟨hs,hs,?_⟩,fun e he hm => mem_image.mpr
    ⟨_,hm,back _ he hm⟩⟩
  obtain ⟨_,hb,k,g,hg,he,hi'⟩ := ha
  rw [he] at hb
  have mem : ∀ i ∈ ends ∪ interior, g i ∈ verts (merged C x y) := by
    intro i h
    rw [← (incidence k).2.1] at h
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp h
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hi)
  refine ⟨k,σ ∘ g,?_,?_,?_⟩
  · intro i h j hj heq
    exact hg h hj ((hσ _ (mem i h)).symm.trans
      ((congrArg (send x y) heq).trans (hσ _ (mem j hj))))
  · change image (image σ) a.1 = _
    rw [he]
    unfold edges
    rw [image_image]
    exact image_congr fun e _ => image_image
  · change a.2 = _
    rw [hi']
    unfold inside
    apply image_congr
    intro i hi
    exact (fixσ _ (hi'.symm ▸ mem_image_of_mem g hi)).symm


end JSP621.Score.Five
