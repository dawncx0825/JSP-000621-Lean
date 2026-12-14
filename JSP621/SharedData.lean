module
public import JSP621.SharedPath

/-! Geometry at an even port in either shared-row configuration. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction FiveFrame SharedFrame
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T e L : Finset α}
  {g : ℕ → α} {i : ℕ} {x : α}
local notation "N" => insert T G
local notation "B" => del (insert T G) (verts A)
local notation "P" => offPair (insert T G) A g
local notation "E" => ({0,2,4} : Finset ℕ)
variable (d : SharedRow H G A D T g)
include d

theorem joined : Joined N A g := by
  intro L lc i hi inside
  have ir := (show ({0,2} : Finset ℕ) ⊆ E by decide) hi
  rcases d.other with b|c
  · obtain ⟨s,_,cs⟩ := d.common b
    exact ⟨s,mem_inter.mpr ⟨cs 4 (by decide),inside (cs i ir)⟩⟩
  obtain ⟨sub,eq,_,co⟩ := d.tight c
  let J := del D T
  let R := J.filter (fun e => e ⊆ L)
  have cl : IsClosedIn J R := by
    refine ⟨filter_subset _ _,?_⟩
    intro e he hit
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp hit
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xv
    exact mem_filter.mpr ⟨he,lc _ (sub he) x xe ((mem_filter.mp hf).2 xf)⟩
  obtain ⟨u,up⟩ := card_pos.mp (show 0 < (P i).card by rw [(d.edge ir).2.2.1]; decide)
  have vert : u ∈ verts J := eq.symm ▸ (d.edge ir).2.2.2.2 up
  obtain ⟨f,hf,uf⟩ := in_verts_iff.mp vert
  have fr : f ∈ R := mem_filter.mpr ⟨hf,lc _ (sub hf) _ uf (inside up)⟩
  have jr := Merge.connected_subset co cl (Subset.refl _) (mem_verts_of_mem fr uf) vert
  obtain ⟨y,yp⟩ := card_pos.mp (show 0 < (P 4).card by rw [(d.edge (by decide)).2.2.1]; decide)
  have yv : y ∈ verts J := eq.symm ▸ (d.edge (by decide)).2.2.2.2 yp
  obtain ⟨f,hf,yf⟩ := in_verts_iff.mp yv
  exact ⟨y,mem_inter.mpr ⟨yp,(mem_filter.mp (jr hf)).2 yf⟩⟩

private theorem all_high (b : ∃ p, Label five D p) (xd : x ∈ verts D) : 3 ≤ deg N x := by
  obtain ⟨p,r⟩ := d.flip b
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (verts five).image p by rwa [r.label.support])
  obtain ⟨e,he,ie,j,hj⟩ := (show ∀ i ∈ verts five, ∃ e ∈ five, i ∈ e ∧
    (e ∩ E).Nonempty by decide +kernel) _ hi
  exact d.high (r.on (mem_inter.mp hj).2) (d.sd (r.label.edge he))
    (mem_image_of_mem _ (mem_inter.mp hj).1) (mem_image_of_mem _ ie)

private theorem safe_five (b : ∃ p, Label five D p) (xp : x ∈ P 0) :
    ∃ e ∈ N \ A, x ∈ e ∧ g 0 ∉ e ∧ g 3 ∉ e ∧ Disjoint e (Five.top g) ∧
      ∀ y ∈ e, y ≠ g 4 → 3 ≤ deg N y := by
  have topA : Five.top g ⊆ verts A := by
    intro y hy
    simp only [Five.top,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> exact d.label.vertex (by decide)
  by_cases x4 : x ∈ P 4
  · obtain ⟨a4,d4,_,dis,_⟩ := d.edge (by decide : 4 ∈ E)
    have out : ∀ i ∈ ({0,1,2,3} : Finset ℕ), g i ∉ insert (g 4) (P 4) := by
      intro i hi hit
      have iv := (show ({0,1,2,3} : Finset ℕ) ⊆ seven by decide) hi
      have v := d.label.vertex ((show seven ⊆ verts five by decide) iv)
      have eq := (mem_insert.mp hit).resolve_right (disjoint_right.mp dis v)
      exact (by decide : 4 ∉ ({0,1,2,3} : Finset ℕ)) (d.inj iv (by decide) eq ▸ hi)
    refine ⟨_,a4,mem_insert_of_mem x4,out _ (by decide),out _ (by decide),?_,
      fun _ hy _ => d.all_high b (mem_verts_of_mem d4 hy)⟩
    apply disjoint_right.mpr
    intro y hy
    simp only [Five.top,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> exact out _ (by decide)
  obtain ⟨p,r⟩ := d.flip b
  have out : p 6 ∉ verts A := fun h => r.hub.2 (d.vd ▸ mem_inter.mpr ⟨h,r.hub.1⟩)
  obtain ⟨e,he,ie,pe⟩ := r.spoke (d.on (by decide : 4 ∈ E))
  have eq := (d.unique (d.on (by decide : 4 ∈ E))).unique
    ⟨mem_sdiff.mpr ⟨d.sd he,fun h => out (mem_verts_of_mem h pe)⟩,ie⟩
    ⟨(d.edge (by decide)).1,mem_insert_self _ _⟩
  have s4 := (mem_insert.mp (eq ▸ pe : p 6 ∈ insert (g 4) (P 4))).resolve_left
    (fun h => r.hub.2 (h.symm ▸ d.on (by decide)))
  have xv := (d.edge (by decide)).2.2.2.2 xp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (show x ∈ (verts five).image p by
    rw [r.label.support];exact (mem_sdiff.mp xv).1)
  have kr : k ∈ ({1,3,5} : Finset ℕ) := by
    have kh : k ≠ 6 := fun h => x4 (h.symm ▸ s4)
    have kn : k ∉ E := fun h => (mem_sdiff.mp xv).2 (r.on h)
    exact (show ∀ i ∈ verts five, i ≠ 6 → i ∉ E → i ∈ ({1,3,5} : Finset ℕ) by decide) k hk kh kn
  have pd := r.label.edge (show {1,3,5} ∈ five by decide)
  have dis : Disjoint (({1,3,5} : Finset ℕ).image p) T := by
    apply disjoint_left.mpr
    intro y hy yt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have t : p u ∈ (E).image p := by rw [r.row] at yt;simpa using yt
    obtain ⟨v,hv,eq⟩ := mem_image.mp t
    exact disjoint_left.mp (by decide : Disjoint E ({1,3,5} : Finset ℕ)) hv
      (r.inj ((show E ⊆ seven by decide) hv) ((show ({1,3,5} : Finset ℕ) ⊆ seven by decide) hu) eq ▸ hu)
  have far := (mem_filter.mp (d.outside (mem_filter.mpr ⟨pd,dis⟩))).2
  exact ⟨_,mem_sdiff.mpr ⟨d.sd pd,fun am => disjoint_left.mp far
    (mem_image_of_mem _ kr) (mem_verts_of_mem am (mem_image_of_mem _ kr))⟩,
    mem_image_of_mem _ kr,disjoint_right.mp far (d.label.vertex (by decide)),
    disjoint_right.mp far (d.label.vertex (by decide)),far.mono_right topA,
    fun _ hy _ => d.all_high b (mem_verts_of_mem pd hy)⟩

theorem safe : Safe N A g := by
  intro x xp
  obtain ⟨arm,_,two,_,ps⟩ := d.edge (by decide : 0 ∈ E)
  have en := (mem_sdiff.mp arm).1
  refine ⟨d.high (d.on (by decide : 0 ∈ E)) en (mem_insert_self _ _) (mem_insert_of_mem xp),?_⟩
  rcases d.other with b|c
  · exact Or.inr (d.safe_five b xp)
  obtain ⟨sub,eq,num,co⟩ := d.tight c
  refine Or.inl ⟨_,sub,eq.symm ▸ ps xp,?_,num⟩
  by_contra! low
  have one := le_antisymm (show (del D T).card ≤ 1 by omega) co.1.card_pos
  obtain ⟨f,single⟩ := card_eq_one.mp one
  have fb : f ∈ B := sub (single.symm ▸ mem_singleton_self _)
  have f4 : P 0 ⊆ f := by
    have s : P 0 ⊆ verts (del D T) := by rw [eq];exact ps
    rwa [single,verts_singleton] at s
  have ne : insert (g 0) (P 0) ≠ f := fun h => disjoint_right.mp (mem_filter.mp fb).2
    (d.label.vertex (by decide)) (h ▸ mem_insert_self _ _)
  have lim := d.tr.linear.linear _ en _ (mem_filter.mp fb).1 ne
  have := (card_le_card (subset_inter (subset_insert (g 0) (P 0)) f4)).trans lim
  omega

end JSP621.Score.SharedRow
