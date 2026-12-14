module
public import JSP621.DuoOuter

/-!
Compress a two-contact side into one triple, reusing one label of the
side as a new leaf. A hit of this triple can be extended to a cover of
the original side at a cost of at most its covering number minus one.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {t x y l : α} {e : Finset α}

def model (H C : System α) (l x y : α) := insert {l,x,y} (H \ C)

structure Tab (H B C : System α) (t x y l : α) : Prop extends Duo H B C t where
  terminals : terms H C t = {x,y}
  xy : x ≠ y
  leaf : l ∈ verts C \ {x,y}

theorem Duo.build (d : Duo H B C t) : ∃ x y l, Tab H B C t x y l := by
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp d.terms2
  obtain ⟨f,hf⟩ := nonempty_of_mem_comps d.hc
  have ns : ¬ verts C ⊆ {x,y} := by
    intro s
    have := card_le_card (show f ⊆ {x,y} from fun _ h => s (mem_verts_of_mem hf h))
    rw [card_pair xy,d.first.cl.1.1.card3 _ (comp_subset d.hc hf)] at this
    omega
  obtain ⟨l,hl⟩ := sdiff_nonempty.mpr ns
  exact ⟨x,y,l,d,eq,xy,hl⟩

namespace Tab

theorem old (d : Tab H B C t x y l) : ({l,x,y} : Finset α) ⊆ verts C := by
  rw [← d.terminals]
  exact insert_subset (mem_sdiff.mp d.leaf).1 inter_subset_left

theorem fresh (d : Tab H B C t x y l) : l ∉ verts (H \ C) := by
  intro h
  have m := mem_inter.mpr ⟨h,(mem_sdiff.mp d.leaf).1⟩
  rw [inter_verts_sdiff_comp d.hc,d.terminals] at m
  exact (mem_sdiff.mp d.leaf).2 m

theorem new (d : Tab H B C t x y l) : ({l,x,y} : Finset α) ∉ H \ C :=
  fun h => d.fresh (mem_verts_of_mem h (by simp))

theorem closed (d : Tab H B C t x y l) : ClassQ (model H C l x y) := by
  apply (d.first.cl.sub (show H \ C ⊆ H from sdiff_subset)).add_leaf d.fresh (by simp)
  · rw [card_insert_of_notMem (mem_sdiff.mp d.leaf).2,card_pair d.xy]
  intro f hf
  exact (card_le_card (inter_subset_inter (Subset.refl _) d.old)).trans (d.no_private hf)

theorem connected (d : Tab H B C t x y l) : Connected (model H C l x y) := by
  apply connected_of_ncomp d.closed.1
  apply ncomp_insert_of_meets d.ncomp
  exact ⟨x,mem_inter.mpr ⟨by simp,terms_subset_verts_sdiff d.hc (by simp [d.terminals])⟩⟩

theorem tau_model (d : Tab H B C t x y l) : tau (model H C l x y) = tau B + 2 := by
  apply le_antisymm
  · obtain ⟨U,hu,_⟩ := exists_tauSet (d.first.cl.1.mono (show H \ C ⊆ H from sdiff_subset)).edges_nonempty
    have hit : IsTransversal (model H C l x y) (insert l U) := by
      intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨l,by simp⟩
      exact isTransversal_mono (subset_insert _ _) hu.1 _ hf
    have := (tau_le_card hit).trans (card_insert_le _ _)
    have := hu.2
    have := d.outer_tau
    omega
  obtain ⟨U,hu,_⟩ := exists_tauSet d.closed.1.edges_nonempty
  obtain ⟨z,hz⟩ := hu.1 _ (mem_insert_self _ _)
  obtain ⟨ze,zu⟩ := mem_inter.mp hz
  obtain ⟨V,hv,zv⟩ := d.crit.available (d.first.cl.1.mono (comp_subset d.hc)).edges_nonempty
    (d.old ze)
  have hit : IsTransversal H (U.erase z ∪ V) := by
    intro f hf
    by_cases fc : f ∈ C
    · exact isTransversal_mono subset_union_right hv.1 _ fc
    obtain ⟨w,hw⟩ := hu.1 f (mem_insert_of_mem (mem_sdiff.mpr ⟨hf,fc⟩))
    obtain ⟨wf,wu⟩ := mem_inter.mp hw
    by_cases wz : w = z
    · exact ⟨w,mem_inter.mpr ⟨wf,mem_union_right _ (wz.symm ▸ zv)⟩⟩
    exact ⟨w,mem_inter.mpr ⟨wf,mem_union_left _ (mem_erase.mpr ⟨wz,wu⟩)⟩⟩
  have := (tau_le_card hit).trans (card_union_le _ _)
  rw [d.total,card_erase_of_mem zu,hu.2,hv.2] at this
  have : 0 < U.card := card_pos.mpr ⟨z,zu⟩
  have := hu.2
  omega

theorem counts (d : Tab H B C t x y l) :
    size (model H C l x y) < size H ∧ value unitCost (model H C l x y) = 3 := by
  have both : ({x,y} : Finset α) ⊆ verts (H \ C) := d.terminals ▸ terms_subset_verts_sdiff d.hc
  have hv : verts (model H C l x y) = insert l (verts (H \ C)) := by
    rw [model,verts_insert,insert_union,union_eq_right.mpr both]
  have he : (model H C l x y).card = (H \ C).card + 1 := card_insert_of_notMem d.new
  have hn := card_verts_sdiff_comp d.hc
  rw [d.terms2] at hn
  have hm := card_sdiff_add_card_eq_card (comp_subset d.hc)
  have hsize := sparse_count (d.first.cl.1.mono (comp_subset d.hc))
    (d.first.cl.sub (comp_subset d.hc)).2.1 (nonempty_of_mem_comps d.hc)
  have eq := d.eq
  have val := d.val
  rw [ordinary_value,d.total] at eq
  rw [ordinary_value] at val
  unfold size
  rw [ordinary_value,hv,he,card_insert_of_notMem d.fresh,d.tau_model]
  have := d.many
  constructor <;> omega

end Tab
end JSP621.Merge
