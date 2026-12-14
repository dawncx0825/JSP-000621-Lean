module
public import JSP621.QCost

/-! Pull back an isolated folded component. All three original rim
points reappear, while its complement is unchanged. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {W : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z

theorem separate (d : QFold N A g W z) (cost : tau R + 2 = tau N)
    {S : System α} (s : S ⊆ M) (le : value unitCost S ≤ 4)
    (hit : verts S ∩ verts A = {z}) (far : Disjoint (verts S) (verts (M \ S))) :
    ∃ D ⊆ R, verts D ∩ verts A = W ∧ Disjoint (verts D) (verts (R \ D)) ∧
      value unitCost D ≤ 0 := by
  let D := (R).filter (fun e => e.image p ∈ S)
  have sd : D ⊆ R := filter_subset _ _
  have zs : z ∈ verts S :=
    (mem_inter.mp (show z ∈ verts S ∩ verts A by rw [hit];simp)).1
  have out : ∀ e ∈ R \ D, e.image p ∈ M \ S := by
    intro e he
    obtain ⟨h,n⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ h,fun m => n (mem_filter.mpr ⟨h,m⟩)⟩
  have eq : M \ S = R \ D := by
    ext e
    constructor
    · intro h
      obtain ⟨he,no⟩ := mem_sdiff.mp h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      rw [d.unmoved (fun hz => disjoint_left.mp far zs (mem_verts_of_mem h hz))]
      exact mem_sdiff.mpr ⟨hr,fun m => no (mem_filter.mp m).2⟩
    intro h
    have he := out _ h
    rwa [d.unmoved (fun hz => disjoint_left.mp far zs (mem_verts_of_mem he hz))] at he
  have pin : ∀ x ∈ verts D, p x ∈ verts S := by
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact mem_verts_of_mem (mem_filter.mp he).2 (mem_image_of_mem _ xe)
  have dis : Disjoint (verts D) (verts (R \ D)) := by
    apply disjoint_left.mpr
    intro x hx xo
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp xo
    exact disjoint_left.mp far (pin _ hx) (mem_verts_of_mem (out _ he) (mem_image_of_mem _ xe))
  have wd : W ⊆ verts D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (d.rim hx)
    obtain ⟨e,⟨he,xe⟩,_⟩ := d.arm hi
    by_contra no
    have eo := out _ (mem_sdiff.mpr ⟨he,fun h => no (mem_verts_of_mem h xe)⟩)
    exact disjoint_left.mp far zs (mem_verts_of_mem eo (mem_image.mpr ⟨_,xe,ite_eq_left hx⟩))
  refine ⟨D,sd,Subset.antisymm ?_ (subset_inter wd d.wv),dis,?_⟩
  · intro x hx
    by_contra no
    have h := pin _ (mem_inter.mp hx).1
    rw [pinch,ite_eq_right no] at h
    exact no ((mem_singleton.mp (hit ▸ mem_inter.mpr ⟨h,(mem_inter.mp hx).2⟩)).symm ▸ d.zw)
  have mapD : D.image (image p) = S := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hf).2
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (s he)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,he⟩)
  have ce := congrArg card mapD
  rw [card_image_of_injOn (d.map_inj.mono (coe_subset.mpr sd))] at ce
  have sv : verts S ⊆ insert z (verts D \ W) := by
    rw [←mapD]
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp xe
    by_cases uw : u ∈ W
    · simp [pinch,uw]
    rw [pinch,ite_eq_right uw]
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_verts_of_mem hf hu,uw⟩)
  have hn : ∀ e ∈ R, e.Nonempty := fun _ he =>
    card_pos.mp (by rw [d.lin.card3 _ (mem_sdiff.mp he).1];decide)
  have tr := tau_union_of_disjoint (fun _ h => hn _ (sd h))
    (fun _ h => hn _ (mem_sdiff.mp h).1) dis
  rw [union_sdiff_of_subset sd] at tr
  have far' := far
  rw [eq] at far'
  have tm := tau_union_of_disjoint (fun _ he => d.ne _ (s he))
    (fun _ he => hn _ (mem_sdiff.mp he).1) far'
  rw [←eq,union_sdiff_of_subset s,eq] at tm
  have := d.cost
  have := (card_le_card sv).trans (card_insert_le _ _)
  have := card_sdiff_add_card_eq_card wd
  have := d.three
  rw [ordinary_value] at le ⊢
  omega
end QFold
end JSP621.Score
