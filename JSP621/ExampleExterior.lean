module

public import JSP621.ExampleClass

/-! Removing the left block costs four. The unique triple of unavailable
points is a linear sparse insertion, yet it completes the forbidden F. -/

@[expose] public section
namespace JSP621.Example14

open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : ℕ → α}

def residual (g : ℕ → α) := R.image (Finset.image g)

theorem contacts (hg : Set.InjOn g ↑V) :
    (Block.contacts (copy g) 0 (g ∘ left)).card = 2 := by
  rw [Block.contacts,left_block,inside_left,copy,
    ← image_sdiff_of_injOn (inject_edges hg) (show B ⊆ H by decide),card_sigma]
  rw [sum_image ((inject_edges hg).mono (coe_subset.mpr sdiff_subset))]
  refine Eq.trans (b := ∑ e ∈ H \ B, (e ∩ I).card) ?_ structure_check.2.2.2.2.2
  apply sum_congr rfl
  intro e he
  have hv := edge_subset (mem_sdiff.mp he).1
  have hi : I ⊆ V := by decide
  have hu : Set.InjOn g (↑e ∪ ↑I) := hg.mono (Set.union_subset (coe_subset.mpr hv)
    (coe_subset.mpr hi))
  rw [← image_inter_of_injOn e I hu, card_image_of_injOn
    (hg.mono (coe_subset.mpr (inter_subset_left.trans hv)))]

theorem delete (hg : Set.InjOn g ↑V) :
    del (copy g) (Block.inside (g ∘ left)) = residual g := by
  rw [inside_left,copy,del,filter_image,residual,← structure_check.2.2.2.1]
  congr 1
  apply filter_congr
  intro e he
  refine ⟨Disjoint.of_image_finset, fun hd => ?_⟩
  apply disjoint_left.mpr
  intro x hxe hxi
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxe
  obtain ⟨j,hj,heq⟩ := mem_image.mp hxi
  have hji := hg ((show I ⊆ V by decide) hj) (edge_subset he hi) heq
  exact disjoint_left.mp hd hi (hji ▸ hj)

private theorem min_pull (hg : Set.InjOn g ↑V) {T : Finset α}
    (ht : IsTransversal (residual g) T) (h2 : T.card ≤ 2) :
    ∃ S ∈ ({{0,1},{0,3},{0,5}} : Finset (Finset ℕ)), S.image g = T := by
  obtain ⟨S,hs,hc,hm,himg⟩ := pullback (show R ⊆ H by decide) hg ht
  let D := S ∩ (V \ I)
  have hsub : D ⊆ V \ I := inter_subset_right
  have hmin : D ∈ ({{0,1},{0,3},{0,5}} : Finset (Finset ℕ)) := by
    rw [← exterior_minima]
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub, (card_le_card inter_subset_left).trans
      (hc.trans h2), ?_⟩
    intro e he
    obtain ⟨i,hi⟩ := hm e he
    obtain ⟨hie,his⟩ := mem_inter.mp hi
    have hiv : i ∈ V \ I := by
      rw [← structure_check.2.2.2.2.1]
      exact mem_verts_of_mem he hie
    exact ⟨i,mem_inter.mpr ⟨hie,mem_inter.mpr ⟨his,hiv⟩⟩⟩
  have hd : D.card = 2 := (show ∀ X ∈ ({{0,1},{0,3},{0,5}} : Finset (Finset ℕ)),
    X.card = 2 by decide) _ hmin
  refine ⟨D,hmin,eq_of_subset_of_card_le ((image_mono _ inter_subset_left).trans himg) ?_⟩
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr (hsub.trans sdiff_subset))),hd]
  exact h2

theorem residual_tau (hg : Set.InjOn g ↑V) : tau (residual g) = 2 := by
  have hc : IsTransversal (residual g) (({0,1} : Finset ℕ).image g) := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := (show meets R {0,1} by decide) d hd
    exact ⟨g i,image_inter_subset _ _ _ (mem_image_of_mem _ hi)⟩
  have hle := (tau_le_card hc).trans (card_image_le.trans (by decide : ({0,1} : Finset ℕ).card ≤ 2))
  obtain ⟨T,⟨ht,heq⟩,-⟩ := exists_tauSet (E := residual g)
    (fun e he => nonempty g _ (image_mono (Finset.image g) (show R ⊆ H by decide) he))
  obtain ⟨S,hs,rfl⟩ := min_pull hg ht (heq.le.trans hle)
  have h : S ⊆ V ∧ S.card = 2 := (show ∀ X ∈ ({{0,1},{0,3},{0,5}} : Finset (Finset ℕ)),
    X ⊆ V ∧ X.card = 2 by decide) _ hs
  rw [← heq,card_image_of_injOn (hg.mono (coe_subset.mpr h.1)),h.2]

theorem unavailable (hg : Set.InjOn g ↑V) {x : α} (hx : x ∈ U.image g) :
    ¬ Available (residual g) x := by
  rintro ⟨T,⟨ht,he⟩,hxt⟩
  rw [residual_tau hg] at he
  obtain ⟨S,hs,rfl⟩ := min_pull hg ht he.le
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,hji⟩ := mem_image.mp hxt
  have h := (show ∀ X ∈ ({{0,1},{0,3},{0,5}} : Finset (Finset ℕ)),
    X ⊆ V ∧ Disjoint X U by decide) _ hs
  have e := hg (h.1 hj) ((show U ⊆ V by decide) hi) hji
  exact disjoint_left.mp h.2 hj (e.symm ▸ hi)

theorem completes_F (hg : Set.InjOn g ↑V) :
    ¬ F7Free (insert (U.image g) (residual g)) := by
  intro h
  let f : Fin 7 → α := fun i => g i.val
  have hfi : Function.Injective f := by
    intro i j e
    exact Fin.ext (hg (mem_range.mpr (by omega : i.val < 14))
      (mem_range.mpr (by omega : j.val < 14)) e)
  apply h f hfi
  simp only [f,residual,R,U,image_insert,image_singleton]
  exact ⟨by simp,by simp,by simp,by simp,by simp⟩

theorem residual_support (g : ℕ → α) : verts (residual g) = (V \ I).image g := by
  rw [residual,verts_image,show verts R = V \ I from structure_check.2.2.2.2.1]

theorem unavailable_iff (hg : Set.InjOn g ↑V) {x : α} (hx : x ∈ verts (residual g)) :
    ¬ Available (residual g) x ↔ x ∈ U.image g := by
  refine ⟨?_,unavailable hg⟩
  intro hn
  rw [residual_support] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  by_contra h
  have hiu : i ∉ U := fun h' => h (mem_image_of_mem _ h')
  obtain ⟨T,ht,hc,hit,hm⟩ := (show ∀ j ∈ (V \ I) \ U, ∃ T ∈ V.powersetCard 2,
    T.card = 2 ∧ j ∈ T ∧ meets R T by decide +kernel) i (mem_sdiff.mpr ⟨hi,hiu⟩)
  apply hn
  refine ⟨T.image g,⟨?_,?_⟩,mem_image_of_mem _ hit⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj⟩ := hm d hd
    exact ⟨g j,image_inter_subset _ _ _ (mem_image_of_mem _ hj)⟩
  rw [residual_tau hg,card_image_of_injOn (hg.mono (coe_subset.mpr
    (mem_powersetCard.mp ht).1)),hc]

theorem unique_triple (hg : Set.InjOn g ↑V) {T : Finset α}
    (ht : T ⊆ verts (residual g)) (hc : T.card = 3)
    (hu : ∀ x ∈ T, ¬ Available (residual g) x) : T = U.image g := by
  apply eq_of_subset_of_card_le
  · exact fun x hx => (unavailable_iff hg (ht hx)).mp (hu x hx)
  rw [hc]
  exact card_image_le.trans (by decide)

private theorem F_support : ∀ e ∈ insert U R, e ⊆ V ∧ e.card = 3 := by decide +kernel

theorem insert_linear (hg : Set.InjOn g ↑V) :
    IsL3 (insert (U.image g) (residual g)) := by
  rw [residual,← image_insert]
  constructor
  · intro e he
    obtain ⟨u, hu,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hc⟩ := F_support u hu
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr hs)),hc]
  intro e he f hf hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  have huv := fun h : u = v => hne (congrArg (Finset.image g) h)
  have hi : Set.InjOn g (↑u ∪ ↑v) := hg.mono (Set.union_subset
    (coe_subset.mpr (F_support _ hu).1) (coe_subset.mpr (F_support _ hv).1))
  rw [← image_inter_of_injOn u v hi]
  exact card_image_le.trans ((show ∀ e ∈ insert U R, ∀ f ∈ insert U R, e ≠ f →
    (e ∩ f).card ≤ 1 by decide +kernel) u hu v hv huv)

theorem insert_sparse (hg : Set.InjOn g ↑V) :
    Sparse (insert (U.image g) (residual g)) := by
  rw [residual,← image_insert]
  intro S hs
  let J := ((insert U R).image (Finset.image g)).filter (· ⊆ S)
  have hj : J ⊆ (insert U R).image (Finset.image g) := filter_subset _ _
  have hv : verts J ⊆ S := biUnion_subset_iff_forall_subset.mpr
    (fun _ he => (mem_filter.mp he).2)
  change J.card + 2 ≤ S.card
  obtain ⟨K,hk,heq⟩ := subset_image_iff.mp hj
  rw [← heq,verts_image] at hv
  rw [← heq]
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simpa using hs
  have hu : verts K ⊆ V := biUnion_subset_iff_forall_subset.mpr
    (fun _ he => (F_support _ (hk he)).1)
  have hc := card_le_card hv
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr hu))] at hc
  have hlo := (show ∀ D ∈ (insert U R).powerset, D.Nonempty →
    D.card + 2 ≤ (D.biUnion id).card by decide +kernel) K (mem_powerset.mpr hk) hn
  exact (Nat.add_le_add_right card_image_le _).trans (hlo.trans hc)

theorem barrier (hg : Set.InjOn g ↑V) :
    ∃! T : Finset α, T ⊆ verts (residual g) ∧ T.card = 3 ∧
      (∀ x ∈ T, ¬ Available (residual g) x) ∧
      IsL3 (insert T (residual g)) ∧ Sparse (insert T (residual g)) ∧
      ¬ F7Free (insert T (residual g)) := by
  refine ⟨U.image g,⟨?_,?_,fun _ h => unavailable hg h,insert_linear hg,insert_sparse hg,
    completes_F hg⟩,fun T h => unique_triple hg h.1 h.2.1 h.2.2.1⟩
  · rw [residual_support]
    exact image_mono _ (by decide)
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr (show U ⊆ V by decide)))]
  decide

end JSP621.Example14
