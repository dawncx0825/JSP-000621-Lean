module
public import JSP621.QCost
public import JSP621.MarkExpand

/-! The moved arms have distinct reserved pairs. The ordinary part of
each component inherits the incidence budget on exterior points. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H C : System α} {g : ℕ → α}
  {W T : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)
variable (d : QFold N A g W z)
include d

theorem support_sub : verts M ⊆ verts N := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp xe
  unfold pinch
  split
  · exact verts_mono d.sub (d.wv d.zw)
  exact mem_verts_of_mem (mem_sdiff.mp hr).1 hi

theorem marks (s : C ⊆ M) : (C \ (C ∩ R)).card ≤ 2 := by
  have single : ∀ e ∈ C \ (C ∩ R), ∃ x ∈ W.erase z, ∃ r ∈ R, x ∈ r ∧ r.image p = e := by
    intro e he
    obtain ⟨ec,no⟩ := mem_sdiff.mp he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (s ec)
    obtain ⟨x,hx,xr⟩ := d.moved hr (fun h => no (mem_inter.mpr ⟨ec,h⟩))
    exact ⟨x,hx,r,hr,xr,rfl⟩
  classical
  have : Nonempty α := ⟨z⟩
  choose! f hf using single
  have inj : Set.InjOn f ↑(C \ (C ∩ R)) := by
    intro i hi j hj eq
    obtain ⟨v,r,hr,xr,rfl⟩ := hf i hi
    obtain ⟨_,t,ht,xt,rfl⟩ := hf j hj
    rw [d.unique hr xr (d.wv (mem_of_mem_erase v)) t ht (eq.symm ▸ xt)]
  have le := card_le_card (show (C \ (C ∩ R)).image f ⊆ W.erase z by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hf _ hi).1)
  rw [card_image_of_injOn inj,card_erase_of_mem d.zw,d.three] at le
  exact le

theorem reserved (s : C ⊆ M) : Reserved (C \ (C ∩ R)) (C ∩ R) (fun e => e \ V) := by
  constructor
  · intro i hi j hj eq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (s (mem_sdiff.mp hi).1)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (s (mem_sdiff.mp hj).1)
    change r.image p \ V = t.image p \ V at eq
    rw [d.outside,d.outside] at eq
    rw [d.same_pair hr ht (eq.symm ▸ (sdiff_subset : t \ V ⊆ t))]
  intro e he
  obtain ⟨ec,no⟩ := mem_sdiff.mp he
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (s ec)
  refine ⟨sdiff_subset,?_,?_⟩
  · obtain ⟨x,hx,xr⟩ := d.moved hr (fun h => no (mem_inter.mpr ⟨ec,h⟩))
    have : 0 < (r ∩ V).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xr,d.wv (mem_of_mem_erase hx)⟩⟩
    have := card_sdiff_add_card_inter r V
    have := d.lin.card3 _ (mem_sdiff.mp hr).1
    have := d.pair hr
    change (r.image p \ V).card = 2
    rw [d.outside]
    omega
  intro t ht sub
  have tr := (mem_inter.mp ht).2
  change r.image p \ V ⊆ t at sub
  rw [d.outside] at sub
  have eq := d.same_pair hr tr sub
  obtain ⟨u,hu,eu⟩ := mem_image.mp (s (mem_inter.mp ht).1)
  have ut : u = t := (d.old hu (eu.symm ▸ tr)).symm.trans eu
  exact no (mem_inter.mpr ⟨ec,by rw [eq,← ut,eu]; exact tr⟩)

theorem certificate (h : FirstQ H) (sn : size N + 5 ≤ size H) (sr : ClassQ R)
    (pool : ∃ Y : Finset α, 2 ≤ Y.card ∧ Disjoint Y (verts N))
    (s : C ⊆ M) (cr : Critical C) (co : Connected C) : MarkedBound C (C ∩ R) := by
  have n := d.marks s
  obtain ⟨a,b⟩ := d.folded_size
  apply h.marked_bound ⟨inter_subset_left,sr.sub inter_subset_right,cr,co,
    fun _ he => d.triple (s he),by omega,_,d.reserved s⟩
  · have := size_sub s
    unfold size at sn this ⊢
    omega
  obtain ⟨Y,hy,dis⟩ := pool
  have sub := (verts_mono s).trans d.support_sub
  refine ⟨Y ∪ (verts N \ verts C),?_,disjoint_union_left.mpr
    ⟨dis.mono_right sub,sdiff_disjoint⟩⟩
  rw [card_union_of_disjoint (dis.mono_right sdiff_subset)]
  have := card_sdiff_add_card_eq_card sub
  have := card_le_card (verts_mono s)
  omega

end QFold
end JSP621.Score
