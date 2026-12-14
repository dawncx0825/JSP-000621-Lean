module
public import JSP621.CopyEssential
public import JSP621.LowSix

/-! Discharge a six-hit layout using the two copies with at least
two common edges in the finite certificate. -/
@[expose] public section
namespace JSP621.Score.LowBase
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G B : System α} {x : α} {T : Finset α}
  {k : Fin 3} {g : ℕ → α}

private theorem table : ∀ b : Fin 3, ∀ L ∈ sixHits b,
    (Block.core b L).biUnion id ⊆ insert 0 Block.interior ∧
    ∃ v ∈ copies b L, ∃ w ∈ copies b L,
      copyEdges v ≠ copyEdges w ∧ 2 ≤ (copyEdges v ∩ copyEdges w).card := by
  decide +kernel

theorem no_six (d : LowBase (insert T G) B x k g) (six : traces (insert T G) B g ∈ sixHits k)
    (a : TerminalTriple H G T) (first : FirstQ H) (rob : Robust (insert T G)) : False := by
  let L := traces (insert T G) B g
  let S := Block.core k L
  obtain ⟨sub,v,hv,w,hw,ne,n⟩ := table k L six
  let f := extend x g
  have lab : Label S (S.image (image f)) f :=
    ⟨d.extension.mono (coe_subset.mpr sub),rfl⟩
  have ss : S.image (image f) ⊆ insert T G := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact d.six_support six hr
  have copy : ∀ u ∈ copies k L, Copy ((copyEdges u).image (image f)) ∧ copyEdges u ⊆ S := by
    intro u hu
    obtain ⟨inj,s⟩ := (six_copies k L six).1 u hu
    have lab' : Label five (copyEdges u) (vertex u) :=
      ⟨fun i hi j hj => inj i ((show verts five ⊆ seven by decide) hi)
        j ((show verts five ⊆ seven by decide) hj),rfl⟩
    exact ⟨⟨five,by simp,_,lab'.comp (lab.sub s)⟩,s⟩
  obtain ⟨cv,vs⟩ := copy v hv
  obtain ⟨cw,ws⟩ := copy w hw
  have dif : (copyEdges v).image (image f) ≠ (copyEdges w).image (image f) := by
    intro eq
    apply ne
    apply coe_injective
    exact (lab.edge_inj.image_eq_image_iff (coe_subset.mpr vs) (coe_subset.mpr ws)).mp
      (by rw [← coe_image,← coe_image,eq])
  have eq := (cv.overlap cw a first rob ((image_mono _ vs).trans ss)
    ((image_mono _ ws).trans ss) dif).1
  have le := card_le_card (show (copyEdges v ∩ copyEdges w).image (image f) ⊆
      (copyEdges v).image (image f) ∩ (copyEdges w).image (image f) from
    subset_inter (image_mono _ inter_subset_left) (image_mono _ inter_subset_right))
  rw [eq,card_singleton,card_image_of_injOn (lab.edge_inj.mono
    (coe_subset.mpr (inter_subset_left.trans vs)))] at le
  omega

end JSP621.Score.LowBase
