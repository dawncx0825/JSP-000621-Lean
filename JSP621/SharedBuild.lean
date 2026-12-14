module
public import JSP621.SharedFrame

/-! A rim arm cannot reach two labels of the odd row by linearity.
Even vertices have fixed arms on the second copy. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α}
  {g : ℕ → α}
local notation "N" => insert T G
local notation "P" => offPair (insert T G) A g
local notation "E" => ({0,2,4} : Finset ℕ)
local notation "O" => ({1,3,5} : Finset ℕ)
variable (d : SharedRow H G A D T g)
include d

theorem frame (cub : ∀ x ∈ verts A, deg N x = 3) : SharedFrame N A g := by
  refine ⟨d.label,d.sub,d.tr.linear,d.tr.co,d.tr.crit,cub,d.tr.old.sub ?_,?_⟩
  · intro e he
    obtain ⟨en,ea⟩ := mem_sdiff.mp he
    exact (mem_insert.mp en).resolve_left fun eq => ea (eq.symm ▸ d.ta)
  intro i hi
  by_cases even : i ∈ E
  · obtain ⟨arm,_,sz,dis,_⟩ := d.edge even
    exact ⟨sz,dis,arm⟩
  have odd := (show rim \ E ⊆ O by decide) (mem_sdiff.mpr ⟨hi,even⟩)
  obtain ⟨iv,ia⟩ := d.label.rim_two (by simp) hi
  have dg : deg (N \ A) (g i) = 1 := by
    have := split_degree d.sub (g i)
    have := cub _ iv
    omega
  obtain ⟨e,ef⟩ := card_eq_one.mp dg
  have eh : e ∈ (N \ A).filter (g i ∈ ·) := ef.symm ▸ mem_singleton_self _
  obtain ⟨en,ie⟩ := mem_filter.mp eh
  have no : g i ∉ T := by
    intro h
    have im : g i ∈ (E).image g := by rw [d.row] at h;simpa using h
    obtain ⟨k,hk,eq⟩ := mem_image.mp im
    exact even (d.inj ((show E ⊆ seven by decide) hk) ((show rim ⊆ seven by decide) hi) eq ▸ hk)
  have hit : e ∩ verts A = {g i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨ie,iv⟩))
    intro x hx
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    by_cases xt : x ∈ T
    · have eq := (d.tip en xt xe).2
      exact (no ((mem_singleton.mp (eq ▸ mem_inter.mpr ⟨ie,iv⟩)).symm ▸ xt)).elim
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by rwa [d.label.support])
    have jo : j ∈ O := by
      have low := E757.one_le_deg (mem_verts_of_mem en xe)
      have := cub _ xa
      have := split_degree d.sub (g j)
      have jr := d.label.rim_of_two (by simp) hj (by omega)
      exact (show rim \ E ⊆ O by decide) (mem_sdiff.mpr ⟨jr,fun e => xt (d.on e)⟩)
    have oe := d.label.edge (show O ∈ five by decide)
    have lim := d.tr.linear.linear _ (mem_sdiff.mp en).1 _ (d.sub oe)
      (fun q => (mem_sdiff.mp en).2 (q.symm ▸ oe))
    exact mem_singleton.mpr (card_le_one.mp lim _ (mem_inter.mpr ⟨xe,mem_image_of_mem _ jo⟩)
      _ (mem_inter.mpr ⟨ie,mem_image_of_mem _ odd⟩))
  have eq : P i = e.erase (g i) := by
    rw [offPair,armAt,ef,singleton_biUnion]
    change e \ verts A = _
    rw [←sdiff_inter_self_left,hit,sdiff_singleton_eq_erase]
  refine ⟨by rw [eq,card_erase_of_mem ie,d.tr.linear.card3 _ (mem_sdiff.mp en).1],
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2,?_⟩
  rwa [eq,insert_erase ie]

end JSP621.Score.SharedRow
