module
public import JSP621.MixedEnds

/-! A proper selection of two or more common edges of two blocks
cannot stop at the two degree-one ends of an intact block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {O O' H : System α} {b c : Occ α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem overlap_table : ∀ k : Fin 3, ∀ J ∈ (base k).powerset,
    2 ≤ J.card → J.card < 6 →
    let U := verts J ∩ verts (base k \ J)
    3 ≤ U.card ∨ ∃ i ∈ U, 2 ≤ deg J i := by
  decide +kernel

theorem Valid.intact_overlap (hb : Valid O H b) (hc : Valid O' H c)
    (full : score H b.1 b.2 = 2) (hit : ¬ Disjoint b.2 c.2) : b.1 = c.1 := by
  have bval : Valid H H b := ⟨hb.2.1,hb.2⟩
  obtain ⟨z,zb,zc⟩ := not_disjoint_iff.mp hit
  have low : 2 ≤ (c.1 ∩ b.1).card := by
    have d := (show Valid c.1 c.1 c from ⟨Subset.refl _,Subset.refl _,hc.2.2⟩).degree zc
    refine d.trans (card_le_card ?_)
    intro e he
    obtain ⟨he,ze⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨he,(hb.intact_iff full (hc.2.1 he)).mpr
      (not_disjoint_iff.mpr ⟨z,ze,zb⟩)⟩
  by_contra ne
  have lt : (c.1 ∩ b.1).card < 6 := by
    by_contra! ge
    have cb := eq_of_subset_of_card_le (show c.1 ∩ b.1 ⊆ c.1 from inter_subset_left)
      (hc.six.le.trans ge)
    have bc := eq_of_subset_of_card_le (show c.1 ∩ b.1 ⊆ b.1 from inter_subset_right)
      (hb.six.le.trans ge)
    exact ne (bc.symm.trans cb)
  obtain ⟨k,g,hg,he,_⟩ := hc.2.2
  let J := (base k).filter (fun e => e.image g ∈ b.1)
  have sj : J ⊆ base k := filter_subset _ _
  have eq : J.image (image g) = c.1 ∩ b.1 := by
    rw [he,edges]
    ext e
    simp only [J,mem_image,mem_filter,mem_inter]
    constructor
    · rintro ⟨d,⟨hd,hb⟩,rfl⟩;exact ⟨⟨d,hd,rfl⟩,hb⟩
    rintro ⟨⟨d,hd,rfl⟩,hb⟩
    exact ⟨d,⟨hd,hb⟩,rfl⟩
  have count := congrArg Finset.card eq
  rw [card_image_of_injOn ((labels_inj hg k).mono (coe_subset.mpr sj))] at count
  let U := verts J ∩ verts (base k \ J)
  have ends' : U.image g ⊆ verts b.1 \ b.2 := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨iv,io⟩ := mem_inter.mp hi
    obtain ⟨e,ej,ie⟩ := in_verts_iff.mp iv
    obtain ⟨f,hf,fi⟩ := in_verts_iff.mp io
    obtain ⟨hf,no⟩ := mem_sdiff.mp hf
    refine mem_sdiff.mpr ⟨mem_verts_of_mem (mem_filter.mp ej).2 (mem_image_of_mem _ ie),?_⟩
    intro ib
    have fh := hc.2.1 (show f.image g ∈ c.1 by rw [he];exact mem_image_of_mem _ hf)
    exact no (mem_filter.mpr ⟨hf,(hb.intact_iff full fh).mpr
      (not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ fi,ib⟩)⟩)
  have card := card_le_card ends'
  have su : U ⊆ Block.ends ∪ interior := by
    intro i hi
    obtain ⟨e,ej,ie⟩ := in_verts_iff.mp (mem_inter.mp hi).1
    exact label_mem (sj ej) ie
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr su)),bval.end_count] at card
  rcases overlap_table k J (mem_powerset.mpr sj) (by omega) (by omega) with big|⟨i,hi,di⟩
  · exact (by decide : ¬ (3 : ℕ) ≤ 2) (big.trans card)
  have bound := hb.end_one (ends' (mem_image_of_mem _ hi))
  have sub : (J.filter (i ∈ ·)).image (image g) ⊆ b.1.filter (g i ∈ ·) := by
    intro e eh
    obtain ⟨f,hf,rfl⟩ := mem_image.mp eh
    obtain ⟨fj,fi⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp fj).2,mem_image_of_mem _ fi⟩
  have le := (card_le_card sub).trans bound
  rw [card_image_of_injOn ((labels_inj hg k).mono
    (coe_subset.mpr ((filter_subset _ J).trans sj)))] at le
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (di.trans le)

end JSP621.Score
