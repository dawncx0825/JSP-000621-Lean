module
public import JSP621.SharedCubic

/-! On the second copy, the four points off the common row form a
clique. A missing edge avoiding the common row therefore reaches a
different component. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S : System α} {T e : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)

private theorem clique : ∀ R ∈ ({five,six} : Finset (System ℕ)), ∀ t ∈ R,
    (∀ u ∈ t, deg R u = 2) →
    ∀ i ∈ verts R \ t, ∀ j ∈ verts R \ t, ∃ f ∈ R, i ∈ f ∧ j ∈ f := by decide +kernel

theorem hub_external (d : SharedRow H G A D T g) (k : SharedCost N K S T (g 6) c)
    (cp : Copy S) (he : e ∈ N \ K) (away : Disjoint e T) : ¬ e.erase (g 6) ⊆ verts S := by
  intro sub
  have sk := (isClosedIn_of_mem_comps k.special).1
  have sn := (sk.trans k.sub).trans (del_subset _ _)
  have ne : A ≠ S := by
    intro eq
    have hv : g 6 ∈ verts A := d.label.vertex (by decide)
    have lost := verts_mono sk (eq ▸ hv)
    exact (mem_erase.mp (k.support ▸ lost)).1 rfl
  have low := (d.cp.overlap cp d.tr d.first d.rob d.sub sn ne).2.2.2.2
  have many : 1 < (e.erase (g 6)).card := by
    have := d.tr.linear.card3 _ (mem_sdiff.mp he).1
    by_cases h : g 6 ∈ e
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp many
  obtain ⟨R,hr,f,lab⟩ := cp
  obtain ⟨t,ht,et⟩ := mem_image.mp (show T ∈ R.image (image f) by rw [lab.eq];exact k.ts)
  have lift : ∀ z ∈ e.erase (g 6), ∃ i ∈ verts R \ t, f i = z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show z ∈ (verts R).image f by rw [lab.support];exact sub hz)
    exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => disjoint_left.mp away (mem_of_mem_erase hz)
      (et ▸ mem_image_of_mem _ h)⟩,rfl⟩
  obtain ⟨i,hi,rfl⟩ := lift x hx
  obtain ⟨j,hj,rfl⟩ := lift y hy
  obtain ⟨r,hr,ir,jr⟩ := clique R hr t ht (fun u hu =>
    (lab.degree (mem_verts_of_mem ht hu)).trans (low _ (et ▸ mem_image_of_mem _ hu)).2.1) i hi j hj
  have le := d.tr.linear.linear _ (mem_sdiff.mp he).1 _ (sn (lab.edge hr))
    (fun h => (mem_sdiff.mp he).2 (h.symm ▸ sk (lab.edge hr)))
  exact xy (card_le_one.mp le _ (mem_inter.mpr ⟨mem_of_mem_erase hx,mem_image_of_mem _ ir⟩)
    _ (mem_inter.mpr ⟨mem_of_mem_erase hy,mem_image_of_mem _ jr⟩))

end JSP621.Score.SharedRow
