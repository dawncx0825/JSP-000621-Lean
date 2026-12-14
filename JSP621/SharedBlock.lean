module
public import JSP621.SharedFrame

/-! Every nonempty part of a block sees more interior vertices
than edges. Hence an exterior family of gap two with at least
two edges avoids the interior of any intact block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {L J : System α} {b : Occ α} {x y z : α}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem base_bounds : ∀ k : Fin 3, ∀ X ∈ (base k).powerset, X.Nonempty →
    X.card < (verts X ∩ interior).card ∧ (2 ≤ X.card → X.card + 3 ≤ (verts X).card) := by
  decide +kernel

private theorem sub_bounds (v : Valid L L b) (s : J ⊆ b.1) (ne : J.Nonempty) :
    J.card < (verts J ∩ b.2).card ∧ (2 ≤ J.card → J.card + 3 ≤ (verts J).card) := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := v
  rw [hE] at s
  let X := (base k).filter (fun e => e.image g ∈ J)
  have sub : X ⊆ base k := filter_subset _ _
  have eq : X.image (Finset.image g) = J := by
    refine Subset.antisymm ?_ ?_
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hf).2
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (s he)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,he⟩)
  have lab : Label X J g := by
    refine ⟨hg.mono (coe_subset.mpr ?_),eq⟩
    rw [←(incidence k).2.1]
    exact verts_mono sub
  have nx : X.Nonempty := card_pos.mp (by rw [lab.card];exact card_pos.mpr ne)
  obtain ⟨lo,hi⟩ := base_bounds k _ (mem_powerset.mpr sub) nx
  rw [lab.card] at lo
  rw [lab.card,lab.points] at hi
  have incl : (verts X ∩ interior).image g ⊆ verts J ∩ b.2 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [hI]
    exact mem_inter.mpr ⟨lab.vertex (mem_inter.mp hi).1,mem_image_of_mem _ (mem_inter.mp hi).2⟩
  have le := card_le_card incl
  rw [card_image_of_injOn (lab.inj.mono (coe_subset.mpr inter_subset_left))] at le
  exact ⟨lo.trans_le le,hi⟩

theorem Valid.avoid_tight (v : Valid L L b) (full : score L b.1 b.2 = 2)
    (cl : ClassQ L) (sub : J ⊆ L) (many : 2 ≤ J.card) (thin : (verts J).card = J.card + 2)
    (xj : x ∈ verts J) (xi : x ∈ b.2) : False := by
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xj
  have eb := (v.intact_iff full (sub he)).mpr (not_disjoint_iff.mpr ⟨x,xe,xi⟩)
  have ne : (J ∩ b.1).Nonempty := ⟨e,mem_inter.mpr ⟨he,eb⟩⟩
  have lo := (sub_bounds v inter_subset_right ne).1
  have wn : (J \ b.1).Nonempty := by
    apply sdiff_nonempty.mpr
    intro q
    have := (sub_bounds v q ⟨e,he⟩).2 many
    omega
  have sw : J \ b.1 ⊆ L := sdiff_subset.trans sub
  have w := sparse_count (cl.1.mono sw) (cl.sub sw).2.1 wn
  change (J \ b.1).card + 2 ≤ (verts (J \ b.1)).card at w
  have dis : Disjoint (verts (J \ b.1)) (verts (J ∩ b.1) ∩ b.2) := by
    apply disjoint_left.mpr
    intro y hy yi
    obtain ⟨f,hf,yf⟩ := in_verts_iff.mp hy
    exact (mem_sdiff.mp hf).2 ((v.intact_iff full (sw hf)).mpr
      (not_disjoint_iff.mpr ⟨y,yf,(mem_inter.mp yi).2⟩))
  have le := card_le_card (show verts (J \ b.1) ∪ (verts (J ∩ b.1) ∩ b.2) ⊆ verts J from
    union_subset (verts_mono sdiff_subset) (inter_subset_left.trans (verts_mono inter_subset_left)))
  rw [card_union_of_disjoint dis] at le
  have := card_sdiff_add_card_inter J b.1
  omega

theorem Valid.high_limit (v : Valid L L b) (xi : x ∈ b.2) (yi : y ∈ b.2) (zi : z ∈ b.2)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : 3 ≤ deg b.1 x) (dy : 3 ≤ deg b.1 y) (dz : 3 ≤ deg b.1 z) : False := by
  have count : (b.2.filter (fun t => 3 ≤ deg b.1 t)).card ≤ 2 := by
    obtain ⟨_,_,k,g,hg,hE,hI⟩ := v
    have lab : Label (base k) b.1 g := ⟨hg.mono (by rw [show verts (base k) = Block.ends ∪ Block.interior
      from (incidence k).2.1]),hE.symm⟩
    have sub : b.2.filter (fun t => 3 ≤ deg b.1 t) ⊆
        (interior.filter (fun i => 3 ≤ deg (base k) i)).image g := by
      intro t ht
      obtain ⟨ti,dt⟩ := mem_filter.mp ht
      rw [hI] at ti
      obtain ⟨i,ii,rfl⟩ := mem_image.mp ti
      have vert : i ∈ verts (base k) := by
        rw [show verts (base k) = Block.ends ∪ Block.interior from (incidence k).2.1]
        exact mem_union_right _ ii
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨ii,(lab.degree vert).symm ▸ dt⟩,rfl⟩
    exact ((card_le_card sub).trans card_image_le).trans
      ((show ∀ k : Fin 3, (interior.filter (fun i => 3 ≤ deg (base k) i)).card ≤ 2 by decide +kernel) k)
  have sub : {x,y,z} ⊆ b.2.filter (fun t => 3 ≤ deg b.1 t) := insert_subset
    (mem_filter.mpr ⟨xi,dx⟩) (insert_subset (mem_filter.mpr ⟨yi,dy⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨zi,dz⟩)))
  have := (card_le_card sub).trans count
  simp [xy,xz,yz] at this

end JSP621.Score
