module
public import JSP621.QCost

/-! The two separated parity classes exhaust the exterior. Any
remaining component would have no link to the original copy. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {H N A D E : System α} {g : ℕ → α}

theorem closed_part_le (co : Connected N) (sa : A ⊆ N) (na : A.Nonempty)
    (sd : D ⊆ N \ A) (se : E ⊆ N \ A)
    (dd : Disjoint (verts D) (verts ((N \ A) \ D)))
    (de : Disjoint (verts E) (verts ((N \ A) \ E)))
    (inc : verts D ∩ verts A ⊆ verts E) : D ⊆ E := by
  by_contra bad
  have sn : D \ E ⊂ N := by
    refine ⟨sdiff_subset.trans (sd.trans sdiff_subset),fun h => ?_⟩
    obtain ⟨e,he⟩ := na
    exact (mem_sdiff.mp (sd (mem_sdiff.mp (h (sa he))).1)).2 he
  obtain ⟨e,he⟩ := link_exists co (sdiff_nonempty.mpr bad) sn
  obtain ⟨hm,x,hx⟩ := mem_filter.mp he
  obtain ⟨en,nd⟩ := mem_sdiff.mp hm
  obtain ⟨xe,xd⟩ := mem_inter.mp hx
  have xD := verts_mono (show D \ E ⊆ D from sdiff_subset) xd
  have xE : x ∉ verts E := disjoint_right.mp de
    (verts_mono (sdiff_subset_sdiff sd (Subset.refl E)) xd)
  have ea : e ∉ A := fun h => xE (inc (mem_inter.mpr ⟨xD,mem_verts_of_mem h xe⟩))
  have ed : e ∈ D := by_contra fun n => disjoint_left.mp dd xD
    (mem_verts_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨en,ea⟩,n⟩) xe)
  exact nd (mem_sdiff.mpr ⟨ed,fun h => xE (mem_verts_of_mem h xe)⟩)

theorem SingleArms.fold_of_cover (d : SingleArms N A g) {S : Finset ℕ}
    (sub : S ⊆ rim) (cnt : S.card = 3) (cov : covers six S) {i : ℕ} (hi : i ∈ S) :
    QFold N A g (S.image g) (g i) := by
  have inc : S ⊆ eight := sub.trans (by decide)
  refine ⟨d,image_subset_image sub,(card_image_of_injOn (d.inj.mono (coe_subset.mpr inc))).trans cnt,
    ?_,mem_image_of_mem _ hi⟩
  intro e he
  rw [←d.label.eq] at he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨z,hz⟩ := cov _ hf
  exact ⟨g z,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hz).1,
    mem_image_of_mem _ (mem_inter.mp hz).2⟩⟩

theorem SingleArms.contradiction (d : SingleArms N A g) (co : Connected N)
    (val : value unitCost (N \ A) = 1)
    (sep : ∀ W z, QFold N A g W z → ∃ D ⊆ N \ A, verts D ∩ verts A = W ∧
      Disjoint (verts D) (verts ((N \ A) \ D)) ∧ value unitCost D ≤ 0) : False := by
  have a : QFold N A g (evens.image g) (g 0) :=
    d.fold_of_cover (by decide) (by decide) (by decide) (by decide)
  have b : QFold N A g (odds.image g) (g 1) :=
    d.fold_of_cover (by decide) (by decide) (by decide) (by decide)
  obtain ⟨D,sd,ed,dd,vd⟩ := sep _ _ a
  obtain ⟨E,se,ee,de,ve⟩ := sep _ _ b
  let R := N \ A
  have na : A.Nonempty := card_pos.mp (by rw [a.cardA];decide)
  have ds : Disjoint (evens.image g) (odds.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have ij := d.inj ((show odds ⊆ eight by decide) hj) ((show evens ⊆ eight by decide) hi) eq
    exact disjoint_left.mp (by decide : Disjoint evens odds) hi (ij ▸ hj)
  have split : R \ (R \ E) = E := Finset.sdiff_sdiff_eq_self se
  have other : Disjoint (verts (R \ E)) (verts (R \ (R \ E))) := by rw [split];exact de.symm
  have same : D = R \ E := by
    apply Subset.antisymm
    · apply closed_part_le co d.sub na sd sdiff_subset dd other
      intro x hx
      obtain ⟨xd,xa⟩ := mem_inter.mp hx
      obtain ⟨e,he,xe⟩ := in_verts_iff.mp xd
      have no : e ∉ E := fun h => disjoint_left.mp ds (ed ▸ hx)
        (ee ▸ mem_inter.mpr ⟨mem_verts_of_mem h xe,xa⟩)
      exact mem_verts_of_mem (mem_sdiff.mpr ⟨sd he,no⟩) xe
    apply closed_part_le co d.sub na sdiff_subset sd other dd
    intro x hx
    obtain ⟨xr,xa⟩ := mem_inter.mp hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp xr
    have rimx := a.arm_point xa (mem_sdiff.mp he).1 xe
    rw [show rim = evens ∪ odds by decide,image_union,←ed,←ee] at rimx
    exact (mem_union.mp rimx).elim (fun h => (mem_inter.mp h).1)
      (fun h => (disjoint_right.mp de xr (mem_inter.mp h).1).elim)
  have dis : Disjoint (verts D) (verts E) := same.symm ▸ de.symm
  have edges : Disjoint D E := by rw [same];exact sdiff_disjoint
  have full : D ∪ E = R := by rw [same,sdiff_union_of_subset se]
  have hn : ∀ e ∈ R, e.Nonempty := fun _ h =>
    card_pos.mp (by rw [d.lin.card3 _ (mem_sdiff.mp h).1];decide)
  change value unitCost R = 1 at val
  rw [←full,ordinary_value,tau_union_of_disjoint (fun _ h => hn _ (sd h))
    (fun _ h => hn _ (se h)) dis,verts_union,card_union_of_disjoint dis,
    card_union_of_disjoint edges] at val
  rw [ordinary_value] at vd ve
  omega

theorem SingleArms.finish (d : SingleArms N A g) (h : FirstQ H) (cr : Critical N)
    (co : Connected N) (rob : Robust N) (sn : size N ≤ size H) (sr : ClassQ (N \ A))
    (val : value unitCost N = 3)
    (sep : ∀ W z, QFold N A g W z → ∃ D ⊆ N \ A, verts D ∩ verts A = W ∧
      Disjoint (verts D) (verts ((N \ A) \ D)) ∧ value unitCost D ≤ 0) : False := by
  have a : QFold N A g (evens.image g) (g 0) :=
    d.fold_of_cover (by decide) (by decide) (by decide) (by decide)
  exact d.contradiction co (a.ext_value h cr co rob sn sr val).1 sep

end JSP621.Score
