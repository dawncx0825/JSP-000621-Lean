module
public import JSP621.FiveModelShape

/-! The uncut ordinary replacement cannot itself be critical connected.
An intact block at the identified vertex would have three high interior
points, while the three six-edge types each have at most two. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {H N A C : System α} {g : ℕ → α}
  {b : Occ α} {z x : α} {e f : Finset α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
private theorem arm_table : ∀ k : Fin 3, ∀ i ∈ interior, 3 ≤ deg (base k) i →
    ∀ e ∈ base k, i ∈ e → ∀ f ∈ base k, i ∈ f → e ≠ f →
      ∃ j ∈ interior, i ≠ j ∧ (j ∈ e ∨ j ∈ f) ∧ deg (base k) j ≤ 2 := by
  decide +kernel

private theorem arm_low (vb : Valid C C b) (zi : z ∈ b.2) (high : 3 ≤ deg b.1 z)
    (he : e ∈ b.1) (ze : z ∈ e) (hf : f ∈ b.1) (zf : z ∈ f) (ne : e ≠ f) :
    ∃ x ∈ b.2, z ≠ x ∧ (x ∈ e ∨ x ∈ f) ∧ deg b.1 x ≤ 2 := by
  obtain ⟨_,_,k,p,hp,hb,hi⟩ := vb
  have d : Label (base k) b.1 p := ⟨hp.mono (by rw [show verts (base k) = ends ∪ interior
    from (incidence k).2.1]),hb.symm⟩
  have vert : ∀ i ∈ interior, i ∈ verts (base k) := by
    rw [show verts (base k) = ends ∪ interior from (incidence k).2.1]
    exact fun _ h => mem_union_right _ h
  rw [←d.eq] at he hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  rw [hi] at zi
  obtain ⟨i,hi',rfl⟩ := mem_image.mp zi
  obtain ⟨r,ru,eq⟩ := mem_image.mp ze
  obtain ⟨s,sv,eq'⟩ := mem_image.mp zf
  have iu := d.inj (mem_verts_of_mem hu ru) (vert _ hi') eq
  have iv := d.inj (mem_verts_of_mem hv sv) (vert _ hi') eq'
  obtain ⟨j,hj,ne',h,low⟩ := arm_table k _ hi'
    (high.trans (d.degree (vert _ hi')).ge) _ hu (iu ▸ ru) _ hv (iv ▸ sv)
    (fun h => ne (h ▸ rfl))
  rw [hi]
  exact ⟨p j,mem_image_of_mem _ hj,fun h => ne' (d.inj (vert _ hi') (vert _ hj) h),
    h.imp (mem_image_of_mem _) (mem_image_of_mem _),(d.degree (vert _ hj)).ge.trans low⟩

variable (a : FiveFrame N A g)
include a

theorem model_arm_high (cl : ClassQ M) (vb : Valid M M b) (full : score M b.1 b.2 = 2)
    (he : e ∈ R) (ze : g 0 ∈ e) (xe : x ∈ e) (ne : g 0 ≠ x) (xi : x ∈ b.2) :
    3 ≤ deg b.1 x := by
  have ax : x ∉ verts A := by
    intro xa
    have nt : x ∉ top g := by
      intro xt
      have de : top g ≠ e := fun eq => model_top a (mem_insert_of_mem (eq.symm ▸ he))
      have le := cl.1.1.linear _ (mem_insert_self _ _) _ (model_sub he) de
      exact ne (card_le_one.mp le _ (mem_inter.mpr ⟨mem_insert_self _ _,ze⟩) _
        (mem_inter.mpr ⟨xt,xe⟩))
    have bn : bot g ∉ b.1 := by
      intro hb
      obtain ⟨six,load⟩ := model_load a
      have zero : g 0 ∉ bot g := by
        simp only [bot,mem_insert,mem_singleton]
        rintro (h|h|h) <;> exact (pair_ne a (by decide) (by decide) (by decide)) h
      have two := (low_row vb hb (fun y hy => (E757.deg_mono vb.1 _).trans
        ((load y (mem_union_right _ hy)).2 (fun eq => zero (eq ▸ hy))))
        _ (mem_insert_self _ _)).2.trans ((E757.deg_mono vb.1 _).trans six)
      omega
    have sub : b.1.filter (x ∈ ·) ⊆ (R).filter (x ∈ ·) := by
      intro u hu
      obtain ⟨hu,xu⟩ := mem_filter.mp hu
      have m := vb.1 hu
      simp only [model,mem_insert] at m
      rcases m with rfl|rfl|m
      · exact (nt xu).elim
      · exact (bn hu).elim
      exact mem_filter.mpr ⟨m,xu⟩
    have hi := (show Valid M b.1 b from ⟨vb.1,Subset.refl _,vb.2.2⟩).degree xi
    have := hi.trans ((card_le_card sub).trans (model_low a xa ne.symm))
    omega
  obtain ⟨q,hq,rfl⟩ := mem_image.mp he
  have touch : (q ∩ verts A).Nonempty := by
    rcases model_original ze with z|z <;> exact ⟨_,mem_inter.mpr ⟨z,a.label.vertex (by decide)⟩⟩
  have high := a.outside_high (mem_sdiff.mp hq).1 touch (original_mem ne.symm xe) ax
  have old : N.filter (x ∈ ·) ⊆ N \ A := by
    intro u hu
    obtain ⟨hu,xu⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨hu,fun ua => ax (mem_verts_of_mem ua xu)⟩
  have nz : x ≠ g 3 := fun h => ax (h.symm ▸ a.label.vertex (by decide))
  refine high.trans (card_le_card_of_injOn (image (fold g)) ?_ ?_)
  · intro u hu
    have hit : x ∈ u.image (fold g) :=
      mem_image.mpr ⟨x,(mem_filter.mp hu).2,ite_eq_right nz⟩
    exact mem_filter.mpr ⟨(vb.intact_iff full (model_sub (mem_image_of_mem _ (old hu)))).mpr
      (not_disjoint_iff.mpr ⟨x,hit,xi⟩),hit⟩
  exact (model_inj (model_old_linear a) (cl.sub model_sub).1.1).mono (coe_subset.mpr old)

theorem model_no_intact (cl : ClassQ M) (vb : Valid M M b) (full : score M b.1 b.2 = 2)
    (zi : g 0 ∈ b.2) : False := by
  obtain ⟨u,⟨hu,zu⟩,_⟩ := a.arm (i := 0) (by decide)
  obtain ⟨v,⟨hv,zv⟩,_⟩ := a.arm (i := 3) (by decide)
  let E := u.image (fold g)
  let F := v.image (fold g)
  have er : E ∈ R := mem_image_of_mem _ hu
  have fr : F ∈ R := mem_image_of_mem _ hv
  have nz : g 0 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have ez : g 0 ∈ E := mem_image.mpr ⟨g 0,zu,ite_eq_right nz⟩
  have fz : g 0 ∈ F := mem_image.mpr ⟨g 3,zv,ite_eq_left rfl⟩
  have ne : E ≠ F := by
    intro eq
    have uv := model_inj (model_old_linear a) (cl.sub model_sub).1.1 hu hv eq
    have sz : (u.image (fold g)).card = u.card :=
      (cl.1.1.card3 _ (model_sub er)).trans (a.lin.card3 _ (mem_sdiff.mp hu).1).symm
    exact nz (card_image_iff.mp sz zu (uv.symm ▸ zv)
      ((show fold g (g 0) = g 0 from ite_eq_right nz).trans
        (show fold g (g 3) = g 0 from ite_eq_left rfl).symm))
  have hit : ∀ e ∈ M, g 0 ∈ e → e ∈ b.1 := fun e he hz =>
    (vb.intact_iff full he).mpr (not_disjoint_iff.mpr ⟨_,hz,zi⟩)
  have eb := hit _ (model_sub er) ez
  have fb := hit _ (model_sub fr) fz
  have high : 3 ≤ deg b.1 (g 0) := by
    have sub : {top g,E,F} ⊆ b.1.filter (g 0 ∈ ·) :=
      insert_subset (mem_filter.mpr ⟨hit _ (mem_insert_self _ _) (mem_insert_self _ _),
        mem_insert_self _ _⟩) (insert_subset (mem_filter.mpr ⟨eb,ez⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨fb,fz⟩)))
    have te : top g ≠ E := fun eq => model_top a (mem_insert_of_mem (eq.symm ▸ er))
    have tf : top g ≠ F := fun eq => model_top a (mem_insert_of_mem (eq.symm ▸ fr))
    exact le_trans (by simp [te,tf,ne]) (card_le_card sub)
  obtain ⟨x,xi,zx,hx,lo⟩ := arm_low vb zi high eb ez fb fz ne
  have hi := hx.elim (fun e => model_arm_high a cl vb full er ez e zx xi)
    (fun f => model_arm_high a cl vb full fr fz f zx xi)
  omega

theorem model_final (h : FirstQ H) (sn : size N ≤ size H) (cl : ClassQ M)
    (rob : Robust N) (cr : Critical M) (co : Connected M)
    (high : 2 ≤ value unitCost M) : False := by
  have sm : size M < size H := by have := size_le a;omega
  have core := h.smaller M cl sm M (Subset.refl _) cr co
  have bm : bot g ∈ M := mem_insert_of_mem (mem_insert_self _ _)
  have six : g 6 ∈ bot g := mem_insert_self _ _
  have leaf := leaf_not_compatible bm six (cl.1.1.card3 _ bm) (fun _ he xe =>
    card_le_one.mp (model_load a).1 _ (mem_filter.mpr ⟨he,xe⟩) _ (mem_filter.mpr ⟨bm,six⟩))
  obtain ⟨P,hp⟩ := exists_maximizing M M
  have large := (core P hp).1.resolve_right fun v => leaf v.2.2
  have kc : M ∈ comps M := by rw [comps_eq_singleton co cl.1];exact mem_singleton_self _
  have all : ∀ b ∈ P, g 0 ∈ b.2 := by
    intro b hb
    by_contra no
    have p := model_transfer a cl rob (Subset.refl _) kc (hp.1.1 b hb) no (hp.2.1 b hb)
    rw [sdiff_eq_empty_iff_subset.mpr model_sub] at p
    simp [positions] at p
  have one : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra ne
    exact disjoint_left.mp (hp.1.2 hb hc ne) (all b hb) (all c hc)
  have low : ∑ b ∈ P, score M b.1 b.2 ≤ ∑ _ ∈ P, 1 := by
    apply sum_le_sum
    intro b hb
    have ne : score M b.1 b.2 ≠ 2 := fun eq => model_no_intact a cl (hp.1.1 b hb) eq (all b hb)
    unfold score at ne ⊢
    omega
  rw [sum_const,smul_eq_mul,mul_one] at low
  change amount M P ≤ P.card at low
  unfold excess at large
  omega

end JSP621.Score.Five
