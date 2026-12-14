module
public import JSP621.TerminalSpan

/-!
For each peripheral point of F and each point of Q, choose two incident
edges and a surviving edge. Every endpoint other than the deleted
point reaches the surviving edge in at most one step.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {N : System α} {v : α} {n : ℕ}

private def star : System (Fin 7) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}
private def ring : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

private abbrev Across (R : System (Fin n)) (i : Fin n) : Prop :=
  ∃ e ∈ R, i ∈ e ∧ ∃ f ∈ R, i ∈ f ∧ e ≠ f ∧
    ∃ b ∈ R, i ∉ b ∧ ∀ z ∈ e ∪ f, z ≠ i →
      ∃ r ∈ R, i ∉ r ∧ z ∈ r ∧ (r ∩ b).Nonempty

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
private theorem star_paths : ∀ i : Fin 7, i = 0 ∨ Across star i := by decide +kernel

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
private theorem ring_paths : ∀ i : Fin 8, Across ring i := by decide +kernel

private theorem lift_span {R : System (Fin n)} {g : Fin n → α} {i : Fin n}
    (hg : Function.Injective g) (all : ∀ e ∈ R, e.image g ∈ N)
    (paths : Across R i) : SpansTwo N (g i) := by
  obtain ⟨e,he,ie,f,hf,if',ne,b,hb,ib,reach⟩ := paths
  have good : ∀ r ∈ R, i ∉ r → r.image g ∈ del N {g i} := by
    intro r hr n
    apply mem_del_of_not_mem (all r hr)
    rintro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    exact n (hg eq ▸ hz)
  have bb := good _ hb ib
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ e ∪ f, z ≠ i := by
    by_contra! no
    apply ne
    exact Subset.antisymm (fun _ h => (no _ (mem_union_left _ h)).symm ▸ if')
      (fun _ h => (no _ (mem_union_right _ h)).symm ▸ ie)
  obtain ⟨_,_,_,_,p,hp⟩ := reach _ hz nz
  have pb := mem_image_of_mem g (mem_inter.mp hp).2
  have pv := mem_verts_of_mem bb pb
  let C := compOf (del N {g i}) (g p)
  have cl : IsClosedIn (del N {g i}) C := isClosedIn_compOf _ _
  have bc := cl.2 _ bb (not_disjoint_iff.mpr ⟨_,pb,mem_verts_compOf pv⟩)
  refine ⟨C,mem_comps.mpr ⟨_,pv,rfl⟩,_,all e he,mem_image_of_mem _ ie,
    _,all f hf,mem_image_of_mem _ if',fun eq => ne (image_injective hg eq),?_⟩
  intro w hw nw
  rw [← image_union] at hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨s,hs,is',us,k,hk⟩ := reach _ hu (fun eq => nw (congrArg g eq))
  have sc := cl.2 _ (good _ hs is') (not_disjoint_iff.mpr
    ⟨g k,mem_image_of_mem _ (mem_inter.mp hk).1,
      mem_verts_of_mem bc (mem_image_of_mem _ (mem_inter.mp hk).2)⟩)
  exact mem_verts_of_mem sc (mem_image_of_mem _ us)

theorem spans_Q (bad : ¬ QFree N) (ok : QFree (del N {v})) : SpansTwo N v := by
  unfold QFree at bad
  push Not at bad
  obtain ⟨g,hg,h0,h1,h2,h3,h4,h5⟩ := bad
  have all : ∀ e ∈ ring, e.image g ∈ N := by
    intro e he
    simp only [ring,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  by_cases h : ∃ i, g i = v
  · obtain ⟨i,rfl⟩ := h
    exact lift_span hg all (ring_paths i)
  apply False.elim
  apply ok g hg
  refine ⟨mem_del_of_not_mem h0 ?_,mem_del_of_not_mem h1 ?_,mem_del_of_not_mem h2 ?_,
    mem_del_of_not_mem h3 ?_,mem_del_of_not_mem h4 ?_,mem_del_of_not_mem h5 ?_⟩ <;>
    simp only [mem_insert,mem_singleton] <;>
    rintro (eq|eq|eq) <;> exact h ⟨_,eq.symm⟩

def FHubs (N : System α) (v : α) : Prop :=
  ∃ g : Fin 7 → α, Function.Injective g ∧ v = g 0 ∧
    ({g 0,g 1,g 2} : Finset α) ∈ N ∧ ({g 0,g 3,g 4} : Finset α) ∈ N ∧
    ({g 0,g 5,g 6} : Finset α) ∈ N ∧ ({g 1,g 3,g 5} : Finset α) ∈ N ∧
    ({g 2,g 4,g 6} : Finset α) ∈ N

theorem spans_F (bad : ¬ F7Free N) (ok : F7Free (del N {v})) :
    SpansTwo N v ∨ FHubs N v := by
  unfold F7Free at bad
  push Not at bad
  obtain ⟨g,hg,h0,h1,h2,h3,h4⟩ := bad
  have all : ∀ e ∈ star, e.image g ∈ N := by
    intro e he
    simp only [star,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  by_cases h : ∃ i, g i = v
  · obtain ⟨i,rfl⟩ := h
    rcases star_paths i with rfl|p
    · exact Or.inr ⟨g,hg,rfl,h0,h1,h2,h3,h4⟩
    exact Or.inl (lift_span hg all p)
  apply False.elim
  apply ok g hg
  refine ⟨mem_del_of_not_mem h0 ?_,mem_del_of_not_mem h1 ?_,mem_del_of_not_mem h2 ?_,
    mem_del_of_not_mem h3 ?_,mem_del_of_not_mem h4 ?_⟩ <;>
    simp only [mem_insert,mem_singleton] <;>
    rintro (eq|eq|eq) <;> exact h ⟨_,eq.symm⟩

end JSP621.Score
