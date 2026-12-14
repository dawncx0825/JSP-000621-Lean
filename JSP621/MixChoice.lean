module
public import JSP621.MixHard
/-! In a defective shield, three points of one internal triple never
occur together in a minimum. The local substitution uses two points
and preserves both possible outside contacts. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {K L : System α} {a : Occ α}
  {j T : Finset α} {z u : α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem choice_table : ∀ k : Fin 3, ∀ i ∈ interior, ∀ l ∈ interior,
    i ∉ universal k → ¬ possible k ∅ {i,l} →
      ∃ e ∈ base k, e ⊆ interior ∧
        ∀ S ∈ ((ends ∪ interior) \ e).powerset, hits k S e →
          ∃ R ∈ interior.powersetCard 2, (e ∩ {i,l}) ⊆ R ∧ hits k S R := by
  decide +kernel

theorem Defect.choice (d : Defect K K a j u) (cr : Critical K)
    (hne : ∀ e ∈ K, e.Nonempty) (hz : z ∈ a.2) (bad : ¬ Easy a u z)
    (contact : ∀ p ∈ T, p ∈ a.2 → p = z) (sub : L ⊆ insert T K) (baseL : a.1 ⊆ L) :
    ∃ e ∈ a.1, ∀ U, IsTauSet L U → ¬ e ⊆ U := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have hu := d.inside
  have hf := d.extra
  have hhit := d.hit
  have h := d.one
  rw [hE] at hb hf
  rw [hE,hI] at h
  rw [hI] at hu hz
  change 2 - (contacts K k g).card = 1 at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have hni := (defective cr hne hg hb (by omega) hf hi hhit).1
  have hbad : ¬ possible k ∅ {i,l} := by
    rintro ⟨S,hS,hsub⟩
    obtain ⟨_,hc,hh⟩ := mem_optima.mp hS
    have h3 : S.card = 3 := hc.trans (by decide)
    apply bad
    refine ⟨S.image g,card_image_le.trans h3.le,mem_image_of_mem _ (hsub (by simp)),
      mem_image_of_mem _ (hsub (by simp)),?_⟩
    rw [hE]
    exact hits_image hh g (by simp) (Subset.refl _)
  obtain ⟨e,he,int,table⟩ := choice_table k i hi l hl hni hbad
  have ec := ((incidence k).2.2.1 e he).1
  have inj := hg.mono (coe_subset.mpr (int.trans subset_union_right))
  refine ⟨e.image g,by rw [hE];exact mem_image_of_mem _ he,?_⟩
  intro U hU inc
  let V := U \ e.image g
  let S := ((ends ∪ interior) \ e).filter (fun s => g s ∈ U)
  have hs : S ⊆ (ends ∪ interior) \ e := filter_subset _ _
  have hit : hits k S e := by
    intro b hb
    have he' : b.image g ∈ a.1 := by rw [hE];exact mem_image_of_mem _ hb
    obtain ⟨x,hx⟩ := hU.1 _ (baseL he')
    obtain ⟨hx,hxu⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine ⟨y,hy,?_⟩
    by_cases hm : y ∈ e
    · exact Or.inr hm
    exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨label_mem hb hy,hm⟩,hxu⟩)
  obtain ⟨R,hR,hkeep,hcover⟩ := table S (mem_powerset.mpr hs) hit
  have sr : S.image g ⊆ V := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hU⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hU,?_⟩
    intro hm
    obtain ⟨t,ht,hty⟩ := mem_image.mp hm
    exact (mem_sdiff.mp hy).2 (hg (mem_union_right _ (int ht)) (mem_sdiff.mp hy).1 hty ▸ ht)
  have trans : IsTransversal L (V ∪ R.image g) := by
    intro b hbl
    by_cases mem : b ∈ a.1
    · rw [hE] at mem
      exact hits_image hcover g (sr.trans subset_union_left) subset_union_right _ mem
    obtain ⟨x,hx⟩ := hU.1 _ hbl
    obtain ⟨hxb,hxu⟩ := mem_inter.mp hx
    refine ⟨x,mem_inter.mpr ⟨hxb,?_⟩⟩
    by_cases removed : x ∈ e.image g
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp removed
      have ha : g t ∈ a.2 := by rw [hI]; exact mem_image_of_mem _ (int ht)
      have belong : t ∈ ({i,l} : Finset ℕ) := by
        rcases mem_insert.mp (sub hbl) with rfl|hm
        · exact mem_insert_of_mem (mem_singleton.mpr (hg (mem_union_right _ (int ht))
            (mem_union_right _ hl) (contact _ hxb ha)))
        have eq := (d.unique (mem_sdiff.mpr ⟨hm,mem⟩) hxb ha).2
        exact mem_insert.mpr (Or.inl (hg (mem_union_right _ (int ht)) (mem_union_right _ hi) eq))
      exact mem_union_right _ (mem_image_of_mem _ (hkeep (mem_inter.mpr ⟨ht,belong⟩)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hxu,removed⟩)
  have := tau_le_card trans
  have := card_union_le V (R.image g)
  have le := (card_image_le (s := R) (f := g)).trans (mem_powersetCard.mp hR).2.le
  have eq : V.card + (e.image g).card = U.card := card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn inj,ec] at eq
  have := hU.2
  omega
end JSP621.Score
