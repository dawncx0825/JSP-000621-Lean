module
public import JSP621.MergeFinish

/-!
The two-contact side in §5. Count contacts both as terms and as
incidences. Linearity makes the point projection injective. With two
incidences the edge projection is injective by strict matching.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {t z : α} {e : Finset α}

structure Duo (H B C : System α) (t : α) : Prop where
  first : FirstQ H
  blank : Blank H
  eq : value unitCost H = 3
  tip : Tip H t
  ne : B ≠ C
  parts : comps (del H {t}) = {B,C}
  val : value unitCost C = 1
  two : (incidences H C).card = 2

theorem incidence_terms (hl : IsL3 H) (hc : C ∈ comps (del H {t})) :
    (incidences H C).card = (terms H C t).card := by
  let p : Position α → α := fun q => q.2
  have image : (incidences H C).image p = terms H C t := by
    ext x
    rw [← inter_verts_sdiff_comp hc,mem_inter]
    constructor
    · rintro h
      obtain ⟨⟨e,x⟩,he,rfl⟩ := mem_image.mp h
      obtain ⟨he,hx⟩ := mem_sigma.mp he
      exact ⟨mem_verts_of_mem he (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    rintro ⟨hx,hxc⟩
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨he,mem_inter.mpr ⟨xe,hxc⟩⟩,rfl⟩
  rw [← image,card_image_of_injOn]
  rintro ⟨e,x⟩ he ⟨f,y⟩ hf eq
  change x = y at eq
  subst y
  obtain ⟨he,hx⟩ := mem_sigma.mp he
  obtain ⟨hf,hy⟩ := mem_sigma.mp hf
  obtain ⟨xe,xc⟩ := mem_inter.mp hx
  obtain ⟨xf,_⟩ := mem_inter.mp hy
  have ne : x ≠ t := fun h => x_not_mem_verts_comp hc (h ▸ xc)
  have key : ∀ r ∈ H \ C, x ∈ r → t ∈ r := fun r hr xr =>
    (comp_or_x hc (mem_sdiff.mp hr).1 (not_disjoint_iff.mpr ⟨x,xr,xc⟩)).resolve_left
      (mem_sdiff.mp hr).2
  have ef := eq_of_two_common hl (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1 ne xe
    (key e he xe) xf (key f hf xf)
  change e = f at ef
  subst f
  rfl

theorem Duo.hc (d : Duo H B C t) : C ∈ comps (del H {t}) := by simp [d.parts]
theorem Duo.hb (d : Duo H B C t) : B ∈ comps (del H {t}) := by simp [d.parts]
theorem Duo.cut (d : Duo H B C t) : ∃ c, P3Cut H t (del H {t}) c := by
  obtain ⟨c,h,_⟩ := d.first.p3_clean d.blank d.eq d.tip.mem d.tip.three d.tip.low
  exact ⟨c,h⟩

theorem Duo.terms2 (d : Duo H B C t) : (terms H C t).card = 2 :=
  (incidence_terms d.first.cl.1.1 d.hc).symm.trans d.two

theorem Duo.no_private (d : Duo H B C t) (he : e ∈ H \ C) :
    (e ∩ verts C).card ≤ 1 := by
  obtain ⟨c,h⟩ := d.cut
  have gt := h.matching d.first d.tip.mem {C} (singleton_subset_iff.mpr d.hc) (singleton_nonempty _)
  rw [sum_singleton,singleton_biUnion,link_positions] at gt
  change c C < ((incidences H C).image (fun q : Position α => q.1)).card at gt
  have inj : Set.InjOn (fun q : Position α => q.1) ↑(incidences H C) := card_image_iff.mp
    (le_antisymm card_image_le (by rw [d.two];have := (h.sharp C d.hc).1;omega))
  apply card_le_one.mpr
  intro x hx y hy
  exact congrArg (fun q : Position α => q.2) (inj (x₁ := ⟨e,x⟩) (x₂ := ⟨e,y⟩)
    (mem_sigma.mpr ⟨he,hx⟩) (mem_sigma.mpr ⟨he,hy⟩) rfl)

theorem Duo.many (d : Duo H B C t) : 2 ≤ C.card := by
  by_contra! few
  have := (nonempty_of_mem_comps d.hc).card_pos
  obtain ⟨g,eq⟩ := card_eq_one.mp (show C.card = 1 by omega)
  have gH := comp_subset d.hc (show g ∈ C by simp [eq])
  have ex : ¬ g ⊆ terms H C t := by
    intro s
    have := card_le_card s
    rw [d.first.cl.1.1.card3 _ gH,d.terms2] at this
    omega
  obtain ⟨z,zg,n⟩ := not_subset.mp ex
  have := deg_eq_one_of_single d.hc eq zg n
  have := d.first.p3_degrees d.blank d.eq z (mem_verts_of_mem gH zg)
  omega

theorem Duo.crit (d : Duo H B C t) : Critical C := by
  obtain ⟨_,h⟩ := d.cut
  exact h.critical.component (d.first.cl.1.mono (del_subset H {t})).edges_nonempty d.hc

theorem Duo.total (d : Duo H B C t) : tau H = tau B + tau C + 1 := by
  obtain ⟨_,h⟩ := d.cut
  rw [h.drop,tau_eq_sum_comps (d.first.cl.1.mono (del_subset H {t})).edges_nonempty,d.parts,
    sum_pair d.ne]

theorem Duo.partition (d : Duo H B C t) : del H {t} = B ∪ C := by
  have p := biUnion_comps (d.first.cl.1.mono (del_subset H {t})).edges_nonempty
  rw [d.parts,biUnion_insert,singleton_biUnion] at p
  exact p.symm

theorem Duo.old_low (d : Duo H B C t) (z : α) : deg (H \ C) z ≤ 1 ∨ z ∉ verts C := by
  by_cases h : z ∈ verts C
  · left
    have te : ∀ e ∈ H \ C, z ∈ e → t ∈ e := fun e he ze =>
      (comp_or_x d.hc (mem_sdiff.mp he).1 (not_disjoint_iff.mpr ⟨z,ze,h⟩)).resolve_left
        (mem_sdiff.mp he).2
    have n : z ≠ t := fun eq => x_not_mem_verts_comp d.hc (eq ▸ h)
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,ze⟩ := mem_filter.mp he
    obtain ⟨hf,zf⟩ := mem_filter.mp hf
    exact eq_of_two_common d.first.cl.1.1 (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1
      n ze (te _ he ze) zf (te _ hf zf)
  exact Or.inr h

end JSP621.Merge
