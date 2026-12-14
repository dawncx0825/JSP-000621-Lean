module
public import JSP621.LowSix

/-! In a three-hit exception every link meets a row of the block.
All other edges at that row meet a point of degree at least four.
Thus an obstruction contained in the subcubic points and connected
after deletion cannot use even one link. -/
@[expose] public section
namespace JSP621.Score.LowBase
open E757 PA757 Finset Packing Block P3Base
variable {α : Type*} [DecidableEq α] {N B C : System α} {x : α}
  {k : Fin 3} {g : ℕ → α}

private theorem table : ∀ b : Fin 3, ∀ L ∈ threeHits b,
    L.biUnion id ∈ base b ∧ 4 ≤ degree b 8 ∧
      (∀ i ∈ L.biUnion id, i ∈ Block.interior ∧
        ∀ r ∈ base b, i ∈ r → r = L.biUnion id ∨ 8 ∈ r) := by
  decide +kernel

theorem base_degree (d : LowBase N B x k g) (i : ℕ) :
    degree k i ≤ deg B (g i) := by
  have inj := (labels_inj d.inj k).mono
    (coe_subset.mpr (filter_subset (fun e => i ∈ e) (base k)))
  unfold degree
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨d.block (mem_image_of_mem _ ha),mem_image_of_mem _ ia⟩

theorem high_row (d : LowBase N B x k g) (miss : ¬ Missing N B g)
    (three : traces N B g ∈ threeHits k) :
    ∃ y, 4 ≤ deg N y ∧ ∃ R ∈ B, (∀ e ∈ N \ B, (e ∩ R).Nonempty) ∧
      ∀ e ∈ B, (e ∩ R).Nonempty → e = R ∨ y ∈ e := by
  obtain ⟨row,n8,alt⟩ := table k _ three
  have bn : B ⊆ N := by rw [d.star];exact del_subset _ _
  refine ⟨g 8,n8.trans ((d.base_degree 8).trans (E757.deg_mono bn _)),_,
    d.block (mem_image_of_mem (image g) row),?_,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := all_traces miss he
    exact ⟨g i,mem_inter.mpr ⟨(mem_filter.mp hi).2,
      mem_image_of_mem g (mem_biUnion.mpr ⟨_,mem_image_of_mem _ he,hi⟩)⟩⟩
  intro e he meet
  obtain ⟨w,hw⟩ := meet
  obtain ⟨we,wr⟩ := mem_inter.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp wr
  obtain ⟨ii,test⟩ := alt i hi
  rw [d.rest] at he
  have eb := (mem_union.mp he).resolve_left fun del =>
    disjoint_left.mp (mem_filter.mp del).2 we (mem_image_of_mem _ ii)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp eb
  obtain ⟨j,hj,eq⟩ := mem_image.mp we
  have ji := d.inj (label_mem hr hj) (mem_union_right _ ii) eq
  exact (test r hr (ji ▸ hj)).imp (congrArg (image g)) (mem_image_of_mem g)

theorem three_false (d : LowBase N B x k g) (miss : ¬ Missing N B g)
    (three : traces N B g ∈ threeHits k)
    (sub : C ⊆ N) (xc : x ∈ verts C)
    (low : ∀ z ∈ verts C, deg N z ≤ 3)
    (supp : verts (del C {x}) = (verts C).erase x) (co : Connected (del C {x})) :
    False := by
  obtain ⟨y,hy,R,rb,meet,alt⟩ := d.high_row miss three
  have bn : B ⊆ N := by rw [d.star];exact del_subset _ _
  have ym : y ∉ verts C := fun h => by have := low _ h;omega
  have unique : ∀ r ∈ del C {x}, (r ∩ R).Nonempty → r = R := by
    intro r hr m
    obtain ⟨rc,off⟩ := mem_filter.mp hr
    have rb : r ∈ B := by rw [d.star];exact mem_filter.mpr ⟨sub rc,off⟩
    exact (alt r rb m).resolve_right fun h => ym (mem_verts_of_mem rc h)
  obtain ⟨e,ec,xe⟩ := in_verts_iff.mp xc
  have eb : e ∉ B := fun h => d.fresh (mem_verts_of_mem h xe)
  have sd : e.erase x ⊆ verts (del C {x}) := by
    rw [supp]
    exact erase_subset_erase _ fun _ h => mem_verts_of_mem ec h
  obtain ⟨u,hu⟩ := meet e (mem_sdiff.mpr ⟨sub ec,eb⟩)
  obtain ⟨ue,ur⟩ := mem_inter.mp hu
  have ux : u ≠ x := fun eq => d.fresh (eq ▸ mem_verts_of_mem rb ur)
  obtain ⟨r,hr,ru⟩ := in_verts_iff.mp (sd (mem_erase.mpr ⟨ux,ue⟩))
  have rc : R ∈ del C {x} := unique r hr ⟨u,mem_inter.mpr ⟨ru,ur⟩⟩ ▸ hr
  have full : del C {x} = {R} := by
    have s := singleton_subset_iff.mpr rc
    refine Subset.antisymm ?_ s
    by_contra no
    have pos := co.2 {R} (del C {x} \ {R}) (singleton_nonempty _) (sdiff_nonempty.mpr no)
      disjoint_sdiff_self_right (union_sdiff_of_subset s)
    rw [verts_singleton] at pos
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨zr,zd⟩ := mem_inter.mp hz
    obtain ⟨f,hf,zf⟩ := in_verts_iff.mp zd
    obtain ⟨hf,nf⟩ := mem_sdiff.mp hf
    exact nf (mem_singleton.mpr (unique f hf ⟨z,mem_inter.mpr ⟨zf,zr⟩⟩))
  rw [full,verts_singleton] at sd
  have le := (card_le_card (subset_inter (erase_subset x e) sd)).trans
    (d.hl.linear e (sub ec) R (bn rb) (fun eq => eb (eq.symm ▸ rb)))
  rw [card_erase_of_mem xe,d.hl.card3 _ (sub ec)] at le
  omega

end JSP621.Score.LowBase
