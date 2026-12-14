module

public import Solution
public import JSP621.Blocks

/-!
The last placements in Liu §5, Lemma 6. The table of one-block
prescriptions suffices for all placements, including nonlinear ones.
In particular we do not need to classify the 3,564 linear layouts.
-/

@[expose] public section

namespace JSP621.Block

open E757

variable {α : Type*} [DecidableEq α]

def inside (f : ℕ → α) : Finset α := interior.image f

def edges (b : Fin 3) (f : ℕ → α) : Finset (Finset α) :=
  (base b).image (Finset.image f)

theorem hits_image {b : Fin 3} {E R : Finset ℕ} (h : hits b E R) (f : ℕ → α)
    {T : Finset α} (he : E.image f ⊆ T) (hr : R.image f ⊆ T) :
    IsTransversal (edges b f) T := by
  intro e hmem
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨i, hi, h'⟩ := h u hu
  refine ⟨f i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hi, ?_⟩⟩
  exact h'.elim (fun hi' => he (Finset.mem_image_of_mem _ hi'))
    (fun hi' => hr (Finset.mem_image_of_mem _ hi'))

theorem prescribe (b : Fin 3) (f : ℕ → α) {x : α} (hx : x ∈ inside f) :
    ∃ R : Finset α, R ⊆ inside f ∧ R.card ≤ 3 ∧ x ∈ R ∧ IsTransversal (edges b f) R := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have h := prescriptions b ∅ (Finset.empty_mem_powerset _)
  rw [ite_eq_right (by decide)] at h
  obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp (h.symm ▸ hi : i ∈ (optima b ∅).biUnion id)
  obtain ⟨hs, hc, hh⟩ := mem_optima.mp hS
  have hc' : S.card = 3 := hc.trans (by decide)
  exact ⟨S.image f, Finset.image_mono _ hs, Finset.card_image_le.trans hc'.le,
    Finset.mem_image_of_mem _ hiS, hits_image hh f (by simp) (Finset.Subset.refl _)⟩

private theorem two_labels (b : Fin 3) {i j : ℕ} (hi : i ∈ interior) (hj : j ∈ interior) :
    ∃ k ∈ ends, ∃ S ∈ optima b {k}, i ∈ S ∧ j ∈ S := by
  by_cases hij : i = j
  · subst j
    have h := prescriptions b {1} (by decide)
    rw [ite_eq_right (by decide)] at h
    obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp
      (h.symm ▸ hi : i ∈ (optima b {1}).biUnion id)
    exact ⟨1, by decide, S, hS, hiS, hiS⟩
  have hp : ({i,j} : Finset ℕ) ∈ interior.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj), Finset.card_pair hij⟩
  rcases two_points b _ hp with ⟨S, hS, hsub⟩ | ⟨S, hS, hsub⟩
  · exact ⟨1, by decide, S, hS, hsub (by simp), hsub (by simp)⟩
  · exact ⟨2, by decide, S, hS, hsub (by simp), hsub (by simp)⟩

/-- A pair in one interior can be prescribed for three interior points
if one suitably chosen end is available. -/
theorem prescribe_two (b : Fin 3) (f : ℕ → α) {x y : α} (hx : x ∈ inside f)
    (hy : y ∈ inside f) :
    ∃ z ∈ ends.image f, ∃ R : Finset α, R ⊆ inside f ∧ R.card ≤ 3 ∧ x ∈ R ∧ y ∈ R ∧
      IsTransversal (edges b f) (insert z R) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, hk, S, hS, hiS, hjS⟩ := two_labels b hi hj
  obtain ⟨hs, hc, hh⟩ := mem_optima.mp hS
  have hc' : S.card ≤ 3 := by rw [hc, cost]; split <;> decide
  exact ⟨f k, Finset.mem_image_of_mem _ hk, S.image f, Finset.image_mono _ hs,
    Finset.card_image_le.trans hc', Finset.mem_image_of_mem _ hiS,
    Finset.mem_image_of_mem _ hjS, hits_image hh f (by simp) (Finset.subset_insert _ _)⟩

private theorem join {A B : Finset (Finset α)} {R S : Finset α}
    (hA : IsTransversal A (R ∪ S)) (hB : IsTransversal B S) :
    IsTransversal (A ∪ B) (R ∪ S) := by
  intro e he
  exact (Finset.mem_union.mp he).elim (hA e)
    (isTransversal_mono Finset.subset_union_right hB e)

private def HasSix (A : Finset (Finset α)) (x y : α) : Prop :=
  ∃ T : Finset α, T.card ≤ 6 ∧ x ∈ T ∧ y ∈ T ∧ IsTransversal A T

private theorem same (a b : Fin 3) {f g : ℕ → α} (hf : ends.image f ⊆ inside g)
    {x y : α} (hx : x ∈ inside f) (hy : y ∈ inside f) :
    HasSix (edges a f ∪ edges b g) x y := by
  obtain ⟨z, hz, R, -, hr, hxr, hyr, hA⟩ := prescribe_two a f hx hy
  obtain ⟨S, -, hs, hzs, hB⟩ := prescribe b g (hf hz)
  refine ⟨R ∪ S, (Finset.card_union_le _ _).trans (Nat.add_le_add hr hs),
    Finset.mem_union_left _ hxr, Finset.mem_union_left _ hyr, join ?_ hB⟩
  exact isTransversal_mono (Finset.insert_subset (Finset.mem_union_right _ hzs)
    Finset.subset_union_left) hA

private theorem separate (a b : Fin 3) {f g : ℕ → α} {x y : α}
    (hx : x ∈ inside f) (hy : y ∈ inside g) :
    HasSix (edges a f ∪ edges b g) x y := by
  obtain ⟨R, -, hr, hxr, hA⟩ := prescribe a f hx
  obtain ⟨S, -, hs, hys, hB⟩ := prescribe b g hy
  exact ⟨R ∪ S, (Finset.card_union_le _ _).trans (Nat.add_le_add hr hs),
    Finset.mem_union_left _ hxr, Finset.mem_union_right _ hys,
    join (isTransversal_mono Finset.subset_union_left hA) hB⟩

theorem two_block_cover (a b : Fin 3) {f g : ℕ → α}
    (hf : ends.image f ⊆ inside g) (hg : ends.image g ⊆ inside f)
    {x y : α} (hx : x ∈ inside f ∪ inside g) (hy : y ∈ inside f ∪ inside g) :
    ∃ T : Finset α, T.card ≤ 6 ∧ x ∈ T ∧ y ∈ T ∧ IsTransversal (edges a f ∪ edges b g) T := by
  rcases Finset.mem_union.mp hx with hxf | hxg <;>
    rcases Finset.mem_union.mp hy with hyf | hyg
  · exact same a b hf hxf hyf
  · exact separate a b hxf hyg
  · rw [Finset.union_comm]
    exact separate b a hxg hyf
  · rw [Finset.union_comm]
    exact same b a hg hxg hyg

/-- In particular all cost-six layouts are pair-compatible. -/
theorem pair_compatible (a b : Fin 3) {f g : ℕ → α}
    (hf : ends.image f ⊆ inside g) (hg : ends.image g ⊆ inside f)
    (ht : 6 ≤ tau (edges a f ∪ edges b g))
    {x y : α} (hx : x ∈ inside f ∪ inside g) (hy : y ∈ inside f ∪ inside g) :
    ∃ T : Finset α, T.card = tau (edges a f ∪ edges b g) ∧ x ∈ T ∧ y ∈ T ∧
      IsTransversal (edges a f ∪ edges b g) T := by
  obtain ⟨T, hT, tx, ty, h⟩ := two_block_cover a b hf hg hx hy
  exact ⟨T, le_antisymm (hT.trans ht) (tau_le_card h), tx, ty, h⟩

end JSP621.Block
