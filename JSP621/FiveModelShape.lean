module
public import JSP621.FiveModelCharge

/-! Both rows are new. The leaf on the lower row detects exactly
whether that row was deleted. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {N A K : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : FiveFrame N A g)
include a

theorem model_six : g 6 ∉ top g ∧ g 6 ∉ verts R := by
  constructor
  · simp only [top,mem_insert,mem_singleton]
    rintro (h|h|h) <;> exact (pair_ne a (by decide) (by decide) (by decide)) h
  intro hv
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact a.no_hub hu (original_mem (pair_ne a (by decide) (by decide) (by decide)) hx)

theorem model_bot : bot g ∉ R :=
  fun h => (model_six a).2 (mem_verts_of_mem h (mem_insert_self _ _))

theorem model_miss (sub : K ⊆ M) (miss : bot g ∉ K) : g 6 ∉ verts K := by
  intro hv
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp hv
  have m := sub he
  simp only [model,mem_insert] at m
  rcases m with rfl|rfl|m
  · exact (model_six a).1 hx
  · exact miss he
  exact (model_six a).2 (mem_verts_of_mem m hx)

omit a in
theorem model_original {e : Finset α} (hx : g 0 ∈ e.image (fold g)) :
    g 0 ∈ e ∨ g 3 ∈ e := by
  obtain ⟨x,xe,eq⟩ := mem_image.mp hx
  by_cases ne : x = g 3
  · exact Or.inr (ne ▸ xe)
  have h : x = g 0 := (show fold g x = x from ite_eq_right ne).symm.trans eq
  exact Or.inl (h ▸ xe)

theorem model_top : top g ∉ insert (bot g) R := by
  intro hm
  rcases mem_insert.mp hm with h | h
  · exact (model_six a).1 (h.symm ▸ (show g 6 ∈ bot g from mem_insert_self _ _))
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  have en := (mem_sdiff.mp he).1
  have no := (mem_sdiff.mp he).2
  have diff : ∀ f ∈ A, ∀ i ∈ e, i ∈ f → ∀ j ∈ e, j ∈ f → i = j :=
    fun _ hf _ ie iv _ je jv => card_le_one.mp
      (a.lin.linear _ en _ (a.sub hf) (fun eq => no (eq.symm ▸ hf))) _
      (mem_inter.mpr ⟨ie,iv⟩) _ (mem_inter.mpr ⟨je,jv⟩)
  have in_e : ∀ i ∈ ({1,2} : Finset ℕ), g i ∈ e := by
    intro i hi
    have ne : g i ≠ g 0 := by
      rcases mem_insert.mp hi with rfl|h
      · exact pair_ne a (by decide) (by decide) (by decide)
      rw [mem_singleton.mp h]
      exact pair_ne a (by decide) (by decide) (by decide)
    apply original_mem (y := g 3) ne
    rw [eq]
    exact mem_insert_of_mem (by simpa using mem_image_of_mem g hi)
  rcases model_original (g := g) (e := e) (by change g 0 ∈ e.image (send (g 0) (g 3));rw [eq];exact mem_insert_self _ _) with h0|h3
  · have f := a.label.edge (show {6,0,1} ∈ five by decide)
    exact (pair_ne a (by decide) (by decide) (by decide)) (diff _ f _ h0
      (mem_image_of_mem _ (by decide)) _ (in_e 1 (by decide)) (mem_image_of_mem _ (by decide)))
  have f := a.label.edge (show {6,2,3} ∈ five by decide)
  exact (pair_ne a (by decide) (by decide) (by decide)) (diff _ f _ h3
    (mem_image_of_mem _ (by decide)) _ (in_e 2 (by decide)) (mem_image_of_mem _ (by decide)))

end JSP621.Score.Five
