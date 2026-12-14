module
public import JSP621.CopyFacts

/-! A distinguished edge with all three vertices of degree two is a
row of F. Its incident edges determine the opposite row uniquely. -/
@[expose] public section
namespace JSP621.Score.Copy
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {A B U : System α} {T e : Finset α}

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
private theorem table : ∀ S ∈ ({five,six} : Finset (System ℕ)), ∀ t ∈ S,
    (∀ i ∈ t, Overlap.valence S i ≤ 2) →
    ∀ e ∈ S, e ∩ t = ∅ →
      (∀ r ∈ S, r ∩ t = ∅ → r = e) ∧ ∀ i ∈ e, Overlap.valence S i = 2 ∧
      ∃ r ∈ S, i ∈ r ∧ (r ∩ t).Nonempty := by decide +kernel

theorem opposite (a : Copy A) (ht : T ∈ A) (low : ∀ i ∈ T, deg A i ≤ 2)
    (he : e ∈ A) (dis : Disjoint e T) :
    (∀ r ∈ A, Disjoint r T → r = e) ∧ ∀ i ∈ e, deg A i = 2 ∧
      ∃ r ∈ A, i ∈ r ∧ (r ∩ T).Nonempty := by
  obtain ⟨S,hs,g,d⟩ := a
  rw [← d.eq] at ht he
  obtain ⟨t,ts,rfl⟩ := mem_image.mp ht
  obtain ⟨p,ps,rfl⟩ := mem_image.mp he
  have off : ∀ r : Finset ℕ, Disjoint (r.image g) (t.image g) → r ∩ t = ∅ := by
    intro r h
    exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ ir it =>
      disjoint_left.mp h (mem_image_of_mem _ ir) (mem_image_of_mem _ it))
  obtain ⟨uniq,each⟩ := table S hs t ts (fun i hi =>
    (d.degree (mem_verts_of_mem ts hi)).le.trans (low _ (mem_image_of_mem _ hi))) p ps (off _ dis)
  constructor
  · intro r hr h
    rw [← d.eq] at hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    rw [uniq u hu (off _ h)]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨n,r,hr,ir,j,hj⟩ := each _ hi
  exact ⟨(d.degree (mem_verts_of_mem ps hi)).symm.trans n,_,d.edge hr,mem_image_of_mem _ ir,
    g j,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hj).1,mem_image_of_mem _ (mem_inter.mp hj).2⟩⟩

private theorem row_sub (a : Copy A) (b : Copy B) (sa : A ⊆ U) (sb : B ⊆ U)
    (ta : T ∈ A) (tb : T ∈ B) (hl : IsL3 U) (low : ∀ x ∈ T, deg U x ≤ 2) : A ⊆ B := by
  have force : ∀ D ⊆ U, Copy D → T ∈ D → ∀ r ∈ U, (r ∩ T).Nonempty → r ∈ D := by
    rintro D sd c td r hr ⟨x,hx⟩
    obtain ⟨xr,xt⟩ := mem_inter.mp hx
    by_contra no
    have sub : D ⊆ U.erase r := fun _ he => mem_erase.mpr ⟨fun eq => no (eq ▸ he),sd he⟩
    have := (c.low _ (mem_verts_of_mem td xt)).trans (E757.deg_mono sub x)
    have := E757.deg_erase_add_one hr xr
    have := low _ xt
    omega
  intro e he
  by_contra no
  have dis : Disjoint e T := disjoint_left.mpr (fun x xe xt =>
    no (force B sb b tb e (sa he) ⟨x,mem_inter.mpr ⟨xe,xt⟩⟩))
  have all := (a.opposite ta (fun x hx => (E757.deg_mono sa x).trans (low x hx)) he dis).2
  have reach : ∀ x ∈ e, ∃ r ∈ B, Disjoint r T ∧ x ∈ r := by
    intro x hx
    obtain ⟨deg2,s,hs,xs,hit⟩ := all x hx
    have pos := b.low x (mem_verts_of_mem (force B sb b tb _ (sa hs) hit) xs)
    by_contra! none
    have sub : B.filter (x ∈ ·) ⊆ (A.erase e).filter (x ∈ ·) := by
      intro r hr
      obtain ⟨hr,xr⟩ := mem_filter.mp hr
      have meet := not_disjoint_iff_nonempty_inter.mp (fun d => none r hr d xr)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => no (eq ▸ hr),
        force A sa a ta r (sb hr) meet⟩,xr⟩
    have le : deg B x ≤ deg (A.erase e) x := card_le_card sub
    have := E757.deg_erase_add_one he hx
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [hl.card3 _ (sa he)];decide)
  obtain ⟨r,hr,rd,_⟩ := reach _ hx
  have uniq := (b.opposite tb (fun x hx => (E757.deg_mono sb x).trans (low x hx)) hr rd).1
  have sub : e ⊆ r := by
    intro z hz
    obtain ⟨s,hs,sd,zs⟩ := reach _ hz
    exact uniq s hs sd ▸ zs
  exact no ((eq_of_subset_of_card_le sub (by rw [hl.card3 _ (sb hr),hl.card3 _ (sa he)])).symm ▸ hr)

theorem shared_high (a : Copy A) (b : Copy B) (ta : T ∈ A) (tb : T ∈ B)
    (ne : A ≠ B) (hl : IsL3 (A ∪ B)) : ∃ v ∈ T, 3 ≤ deg (A ∪ B) v := by
  by_contra! none
  have low : ∀ x ∈ T, deg (A ∪ B) x ≤ 2 := fun x hx => by have := none x hx;omega
  exact ne (Subset.antisymm
    (row_sub a b subset_union_left subset_union_right ta tb hl low)
    (row_sub b a subset_union_right subset_union_left tb ta hl low))

end JSP621.Score.Copy
