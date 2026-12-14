module
public import JSP621.FiveSeparation
public import JSP621.FiveColourInsert

/-! Rotate to the pair 1,4. The arm at 3 and then the lower row
can be added as leaves after checking the top row by colouring. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction FiveFrame Merge
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {w u : α} {L e : Finset α}
local notation "O" => (N \ A)
local notation "R" => merged (N \ A) (g 1) (g 4)
local notation "G" => del (N \ A) (insert (g 0) (insert (g 3) (Singleton.singleton (g 4) : Finset α)))
local notation "X" => insert (g 0) (insert w (Singleton.singleton u : Finset α))
local notation "T" => insert (g 1) (insert (g 0) (Singleton.singleton (g 5) : Finset α))
local notation "B" => insert (g 6) (insert (g 3) (Singleton.singleton (g 2) : Finset α))

variable (a : FiveFrame N A g) (d : Separation N A g w L)
include a d

omit a d in
theorem merge_fixed (he : e ∈ O) (ne : g 4 ∉ e) : e ∈ R := by
  apply mem_image.mpr
  refine ⟨e,he,?_⟩
  exact (image_congr (g:=id) (show ∀ p ∈ e, send (g 1) (g 4) p = id p by
    intro p pe
    have n : p ≠ g 4 := fun eq => ne (eq ▸ pe)
    simp [send,n])).trans image_id

theorem Separation.restored (hf : X ∈ O) (he : e ∈ O) (fe : g 4 ∈ e) :
    insert X (insert (e.image (send (g 1) (g 4))) G) = del R {g 3} := by
  have n4 := d.unique a hf (i:=0) (j:=4) (by decide) (by decide) (by decide) (by simp)
  have n3 := d.unique a hf (i:=0) (j:=3) (by decide) (by decide) (by decide) (by simp)
  apply Subset.antisymm
  · refine insert_subset (mem_del_of_not_mem (merge_fixed (g:=g) hf n4) n3)
      (insert_subset (mem_del_of_not_mem (mem_image_of_mem _ he) ?_) ?_)
    rotate_left
    · intro p hp
      obtain ⟨po,pd⟩ := mem_filter.mp hp
      exact mem_del_of_not_mem (merge_fixed (g:=g) po
        (fun h => disjoint_left.mp pd h (by simp))) (fun h => disjoint_left.mp pd h (by simp))
    intro h
    exact d.unique a he (i:=4) (j:=3) (by decide) (by decide) (by decide) fe
      (original_mem (pair_ne a (i:=3) (j:=1) (by decide) (by decide) (by decide)) h)
  intro p hp
  obtain ⟨pr,pd⟩ := mem_filter.mp hp
  obtain ⟨f,fo,rfl⟩ := mem_image.mp pr
  by_cases ff : g 4 ∈ f
  · have eq := (a.arm (i:=4) (by decide)).unique ⟨fo,ff⟩ ⟨he,fe⟩
    rw [eq]
    exact mem_insert_of_mem (mem_insert_self _ _)
  have same : f.image (send (g 1) (g 4)) = f := (image_congr (g:=id)
    (show ∀ p ∈ f, send (g 1) (g 4) p = id p by
      intro p pe
      have n : p ≠ g 4 := fun eq => ff (eq ▸ pe)
      simp [send,n])).trans image_id
  rw [same] at pd ⊢
  by_cases xf : g 0 ∈ f
  · exact mem_insert.mpr (Or.inl ((a.arm (i:=0) (by decide)).unique ⟨fo,xf⟩ ⟨hf,by simp⟩))
  have th : g 3 ∉ f := fun h => disjoint_left.mp pd h (by simp)
  exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨fo,by simp [disjoint_right,xf,th,ff]⟩))

theorem Separation.top (hw : w ∉ verts A) (hf : X ∈ O) : ClassQ (insert T (del R {g 3})) := by
  obtain ⟨e,⟨he,fe⟩,_⟩ := a.arm (i:=4) (by decide)
  let S := e.image (send (g 1) (g 4))
  have eq := d.restored a hf he fe
  have cg : ClassQ G := by
    apply (a.del_ok 0 (by decide)).1.sub
    intro f fg
    obtain ⟨fo,fd⟩ := mem_filter.mp fg
    exact mem_del_of_not_mem (mem_sdiff.mp fo).1 (fun h => disjoint_left.mp fd h (by simp))
  have sub : insert X (insert S G) ⊆ R := by rw [show insert X (insert S G) = _ from eq];exact del_subset _ _
  have lin := d.linear a
  have lu : IsL3 (insert X (insert S G)) :=
    ⟨fun _ hu => lin.card3 _ (sub hu),fun _ hu _ hv => lin.linear _ (sub hu) _ (sub hv)⟩
  have ta : T ⊆ verts A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact a.label.vertex (by decide)
  have sr : ∀ t ∈ S, t ≠ g 1 → t ∉ L := by
    intro t ht nt tl
    have m := d.mono _ he (d.unique a he (i:=4) (j:=0) (by decide) (by decide) (by decide) fe)
      (d.unique a he (i:=4) (j:=3) (by decide) (by decide) (by decide) fe)
    exact d.out4 ((m t (original_mem nt ht) _ fe).mp tl)
  have zs : g 1 ∈ S := mem_image.mpr ⟨g 4,fe,by simp [send]⟩
  have xf : g 0 ∉ verts (insert S G) := by
    rw [verts_insert]
    intro h
    rcases mem_union.mp h with h|h
    · exact d.unique a he (i:=4) (j:=0) (by decide) (by decide) (by decide) fe
        (original_mem (pair_ne a (by decide) (by decide) (by decide)) h)
    exact disjoint_left.mp (disjoint_verts_del _ _) h (by simp)
  rw [← eq]
  refine colour_class cg lu (pair_ne a (by decide) (by decide) (by decide))
    (pair_ne a (by decide) (by decide) (by decide)) (pair_ne a (by decide) (by decide) (by decide))
    d.out0 d.out5 d.in1 ?_ ?_ (mem_insert_self _ _) xf ⟨w,by simp,d.inW,?_⟩ zs sr ?_
  · intro p hp
    obtain ⟨po,pd⟩ := mem_filter.mp hp
    exact d.mono p po (fun h => disjoint_left.mp pd h (by simp)) (fun h => disjoint_left.mp pd h (by simp))
  · intro p hp zp q hq zq
    exact (a.arm (i:=1) (by decide)).unique ⟨(mem_filter.mp hp).1,zp⟩ ⟨(mem_filter.mp hq).1,zq⟩
  · simp only [mem_insert,mem_singleton]
    rintro (h|h|h) <;> exact hw (h.symm ▸ a.label.vertex (by decide))
  exact fun _ hu => (card_le_card (inter_subset_inter (Subset.refl _) ta)).trans
    (d.contact a (sub hu))

theorem Separation.rejoin (hw : w ∉ verts A) (hf : X ∈ O) : ClassQ (insert T (insert B R)) := by
  obtain ⟨e,⟨he,te⟩,_⟩ := a.arm (i:=3) (by decide)
  have ne : ∀ i ∈ seven, ∀ j ∈ seven, i ≠ j → g i ≠ g j := fun _ hi _ hj => pair_ne a hi hj
  have er := merge_fixed (g:=g) he (d.unique a he (i:=3) (j:=4) (by decide) (by decide) (by decide) te)
  have only : ∀ f ∈ R, g 3 ∈ f → f = e := by
    intro f fr tf
    have low := (original_degree (x:=g 1) O (g 4) (ne 3 (by decide) 1 (by decide) (by decide))).trans
      (a.arm_deg (i:=3) (by decide)).le
    exact card_le_one.mp low _ (mem_filter.mpr ⟨fr,tf⟩) _ (mem_filter.mpr ⟨er,te⟩)
  have eq : R = insert e (del R {g 3}) := by
    refine Subset.antisymm (fun f h => ?_) (insert_subset er (del_subset _ _))
    by_cases tf : g 3 ∈ f
    · exact mem_insert.mpr (Or.inl (only f h tf))
    exact mem_insert_of_mem (mem_del_of_not_mem h tf)
  have ta : T ⊆ verts A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact a.label.vertex (by decide)
  have ba : B ⊆ verts A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact a.label.vertex (by decide)
  have away : ∀ i ∈ ({6,3,2} : Finset ℕ), g i ∉ T := by
    intro i hi hit
    have h : i ∈ seven := (show ({6,3,2} : Finset ℕ) ⊆ seven by decide) hi
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with hit|hit|hit <;> have := a.inj h (by decide) hit <;>
      simp only [mem_insert,mem_singleton] at hi <;> omega
  have lin := d.linear a
  have add : ClassQ (insert T R) := by
    have fresh : g 3 ∉ verts (insert T (del R {g 3})) := by
      rw [verts_insert]
      exact fun h => disjoint_left.mp (disjoint_verts_del _ _)
        ((mem_union.mp h).resolve_left (away _ (by simp))) (by simp)
    rw [eq,insert_comm]
    apply (d.top a hw hf).add_leaf fresh te (lin.card3 _ er)
    intro p hp
    rcases mem_insert.mp hp with rfl|pd
    · rw [inter_comm]
      exact (card_le_card (inter_subset_inter (Subset.refl _) ta)).trans (d.contact a er)
    exact lin.linear _ (mem_filter.mp pd).1 _ er (fun h =>
      disjoint_left.mp (mem_filter.mp pd).2 (h.symm ▸ te) (by simp))
  have fresh : g 6 ∉ verts (insert T R) := by
    rw [verts_insert]
    intro h
    obtain ⟨p,pr,hp⟩ := in_verts_iff.mp ((mem_union.mp h).resolve_left (away _ (by simp)))
    obtain ⟨f,fo,rfl⟩ := mem_image.mp pr
    exact a.no_hub fo (original_mem (pair_ne a (by decide) (by decide) (by decide)) hp)
  rw [insert_comm]
  have cb : B ∈ A := by
    have p := a.label.edge (show {6,2,3} ∈ five by decide)
    rw [image_insert,image_insert,image_singleton,pair_comm (g 2)] at p
    exact p
  apply add.add_leaf fresh (mem_insert_self _ _) (a.lin.card3 _ (a.sub cb))
  intro p hp
  rcases mem_insert.mp hp with rfl|pr
  · have dis : Disjoint T B := by
      apply disjoint_right.mpr
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> exact away _ (by simp)
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
    decide
  exact (card_le_card (inter_subset_inter (Subset.refl _) ba)).trans (d.contact a pr)
end JSP621.Score.Five
