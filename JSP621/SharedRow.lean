module
public import JSP621.FiveOnly
public import JSP621.FiveRank

/-! Two obstructions meeting only in the inserted edge, Liu §15.
The even labels of the first copy lie on the shared row. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α}
  {g : ℕ → α} {u : α} {e : Finset α} {i : ℕ}

structure SharedRow (H G A D : System α) (T : Finset α) (g : ℕ → α) : Prop where
  first : FirstQ H
  tr : TerminalTriple H G T
  rob : Robust (insert T G)
  label : Label five A g
  sub : A ⊆ insert T G
  row : T = {g 0,g 2,g 4}
  sd : D ⊆ insert T G
  other : (∃ p, Label five D p) ∨ Circuit (insert T G) D
  ed : A ∩ D = {T}
  vd : verts A ∩ verts D = T
  degrees : ∀ v ∈ T, deg A v = 2 ∧ deg D v = 2 ∧ deg (insert T G) v = 3

theorem Label.arrange (a : Label five A g) (ta : T ∈ A) (low : ∀ v ∈ T, deg A v = 2) :
    ∃ f, Label five A f ∧ T = {f 0,f 2,f 4} := by
  rw [←a.eq] at ta
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ta
  have table : ∀ t ∈ five, (∀ v ∈ t, deg five v = 2) →
      ∃ k ∈ rim, (Finset.image (rotate k) {0,2,4}) = t := by decide +kernel
  obtain ⟨k,hk,eq⟩ := table t ht (fun v hv =>
    (a.degree (mem_verts_of_mem ht hv)).trans (low _ (mem_image_of_mem _ hv)))
  refine ⟨_,(rotation hk).comp a,?_⟩
  rw [←eq,image_image]
  simp

namespace SharedRow
local notation "N" => insert T G
local notation "P" => offPair (insert T G) A g

theorem of_raw (h : FirstQ H) (tr : TerminalTriple H G T) (rob : Robust N)
    (sa : A ⊆ N) (la : Label five A g) (ta : T ∈ A) (sd : D ⊆ N)
    (other : (∃ p, Label five D p) ∨ Circuit N D)
    (ed : A ∩ D = {T}) (vd : verts A ∩ verts D = T)
    (dd : ∀ v ∈ T, deg A v = 2 ∧ deg D v = 2 ∧ deg N v = 3) :
    ∃ f, SharedRow H G A D T f := by
  obtain ⟨f,lf,rf⟩ := la.arrange ta fun _ hv => (dd _ hv).1
  exact ⟨f,h,tr,rob,lf,sa,rf,sd,other,ed,vd,dd⟩

variable (d : SharedRow H G A D T g)
include d

theorem cp : Copy A := ⟨five,by simp,g,d.label⟩
theorem inj : Set.InjOn g ↑seven := by rw [show seven = verts five by decide];exact d.label.inj
theorem ta : T ∈ A := (mem_inter.mp (show T ∈ A ∩ D by rw [d.ed];simp)).1
theorem td : T ∈ D := (mem_inter.mp (show T ∈ A ∩ D by rw [d.ed];simp)).2
theorem three : T.card = 3 := d.tr.linear.card3 _ (d.sub d.ta)
theorem on (hi : i ∈ ({0,2,4} : Finset ℕ)) : g i ∈ T := by
  rw [d.row]
  simp only [mem_insert,mem_singleton] at *
  grind only

theorem flip (b : ∃ p, Label five D p) : ∃ f, SharedRow H G D A T f := by
  obtain ⟨p,lp⟩ := b
  exact of_raw d.first d.tr d.rob d.sd lp d.td d.sub (Or.inl ⟨g,d.label⟩)
    ((inter_comm _ _).trans d.ed) ((inter_comm _ _).trans d.vd)
    fun _ hv => ⟨(d.degrees _ hv).2.1,(d.degrees _ hv).1,(d.degrees _ hv).2.2⟩

theorem unique (hu : u ∈ T) : ∃! e, e ∈ N \ A ∧ u ∈ e := by
  obtain ⟨da,_,dn⟩ := d.degrees u hu
  have n := split_degree d.sub u
  have h : deg (N \ A) u = 1 := by omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < deg (N \ A) u by omega)
  exact ⟨e,mem_filter.mp he,fun r hr => card_le_one.mp h.le _ (mem_filter.mpr hr) _ he⟩

theorem tip (he : e ∈ N \ A) (hu : u ∈ T) (ue : u ∈ e) :
    e ∈ D ∧ e ∩ verts A = {u} := by
  have lo := (d.degrees u hu).2.1
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (show 1 < deg D u by omega)
  have ex : ∃ f ∈ D, u ∈ f ∧ f ≠ T := by
    by_cases rt : r = T
    · exact ⟨s,(mem_filter.mp hs).1,(mem_filter.mp hs).2,fun eq => rs (rt.trans eq.symm)⟩
    exact ⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,rt⟩
  obtain ⟨f,hf,uf,ne⟩ := ex
  have nf : f ∉ A := fun ha => ne (mem_singleton.mp (d.ed ▸ mem_inter.mpr ⟨ha,hf⟩))
  have eq := (d.unique hu).unique ⟨he,ue⟩ ⟨mem_sdiff.mpr ⟨d.sd hf,nf⟩,uf⟩
  subst e
  refine ⟨hf,eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨uf,mem_verts_of_mem d.ta hu⟩)) ?_ |>.symm⟩
  rw [card_singleton]
  apply le_trans _ (d.tr.linear.linear _ (d.sd hf) _ (d.sub d.ta) ne)
  exact card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,d.vd ▸
    mem_inter.mpr ⟨(mem_inter.mp hz).2,mem_verts_of_mem hf (mem_inter.mp hz).1⟩⟩

theorem edge (hi : i ∈ ({0,2,4} : Finset ℕ)) :
    insert (g i) (P i) ∈ N \ A ∧ insert (g i) (P i) ∈ D ∧
    (P i).card = 2 ∧ Disjoint (P i) (verts A) ∧ P i ⊆ verts D \ T := by
  obtain ⟨e,⟨he,ie⟩,un⟩ := d.unique (d.on hi)
  obtain ⟨ed,eq⟩ := d.tip he (d.on hi) ie
  have id₁ : (N \ A).filter (g i ∈ ·) = {e} := by
    ext f
    rw [mem_filter,mem_singleton]
    exact ⟨un f,fun h => h.symm ▸ And.intro he ie⟩
  have ident : P i = e.erase (g i) := by
    rw [offPair,armAt,id₁,singleton_biUnion]
    change e \ verts A = _
    rw [← sdiff_inter_self_left,eq,sdiff_singleton_eq_erase]
  rw [ident,insert_erase ie,card_erase_of_mem ie,d.tr.linear.card3 _ (d.sd ed)]
  have out : Disjoint (e.erase (g i)) (verts A) := disjoint_left.mpr fun _ hx hv =>
    (mem_erase.mp hx).1 (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨mem_of_mem_erase hx,hv⟩))
  exact ⟨he,ed,rfl,out,fun _ hx => mem_sdiff.mpr ⟨mem_verts_of_mem ed (mem_of_mem_erase hx),
    fun ht => disjoint_left.mp out hx (mem_verts_of_mem d.ta ht)⟩⟩

end SharedRow
end JSP621.Score
