module
public import JSP621.HingeClass
public import JSP621.Defect

/-! A block on the new edges must use a fresh point as an end.
A missing spoke then gives an exterior incidence. If an old edge
contains the two indicated points, it too must be in the block. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset Score Block Packing
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α} {G O : System α}
  {a : Occ α} {f : Finset α}

private theorem witness (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (h : Valid O (swap g G) a) (touch : ¬ a.1 ⊆ G) :
    (g 3 ∈ a.2 ∨ g 5 ∈ a.2) ∧
    ∃ e ∈ R g, e ∉ a.1 ∧ (e ∩ a.2).Nonempty := by
  have hv : Valid (swap g G) (swap g G) a := ⟨h.2.1,h.2.1,h.2.2⟩
  have hv' : Valid O a.1 a := ⟨h.1,Subset.refl _,h.2.2⟩
  have miss : ∀ x ∈ row g, x ∉ a.2 := by
    intro x hx hi
    have := hv'.degree hi
    have := row_low hg hd h.2.1 (block_pattern hv) x hx
    omega
  have two : ∀ u v w, w ∈ row g → {u,v,w} ∈ a.1 → u ∈ a.2 ∧ v ∈ a.2 := by
    intro u v w hw he
    have b := h.two_inside he
    have m := miss _ hw
    have sub : ({u,v,w} : Finset α) ∩ a.2 ⊆ {u,v} := by
      intro z hz
      simp only [mem_inter,mem_insert,mem_singleton] at hz ⊢
      grind
    have eq := eq_of_subset_of_card_le sub ((card_insert_le u {v}).trans (by simpa using b))
    exact ⟨(mem_inter.mp (show u ∈ ({u,v,w} : Finset α) ∩ a.2 by rw [eq];simp)).2,
      (mem_inter.mp (show v ∈ ({u,v,w} : Finset α) ∩ a.2 by rw [eq];simp)).2⟩
  by_cases a0 : {g 3,g 4,g 0} ∈ a.1
  · obtain ⟨i3,i4⟩ := two _ _ _ (by simp [row]) a0
    refine ⟨Or.inl i3,?_⟩
    by_cases a1 : {g 4,g 5,g 1} ∈ a.1
    · by_cases a2 : {g 3,g 6,g 2} ∈ a.1
      · have sub : row g ⊆ verts a.1 \ a.2 := by
          intro z hz
          refine mem_sdiff.mpr ⟨?_,miss _ hz⟩
          simp only [row,image_insert,image_singleton,mem_insert,mem_singleton] at hz
          rcases hz with rfl|rfl|rfl
          · exact mem_verts_of_mem a0 (by simp)
          · exact mem_verts_of_mem a1 (by simp)
          exact mem_verts_of_mem a2 (by simp)
        have cnt := card_le_card sub
        obtain ⟨_,_,k,p,hp,he,hi⟩ := h
        rw [cardRow hg,hv.ends he hi hp,card_image_of_injOn
          (hp.mono (coe_subset.mpr subset_union_left))] at cnt
        exact (show ¬ 3 ≤ ends.card by decide) cnt |>.elim
      exact ⟨{g 3,g 6,g 2},by simp [layout],a2,g 3,mem_inter.mpr ⟨by simp,i3⟩⟩
    exact ⟨{g 4,g 5,g 1},by simp [layout],a1,g 4,mem_inter.mpr ⟨by simp,i4⟩⟩
  obtain ⟨e,he,ne⟩ := not_subset.mp touch
  have m := (mem_union.mp (h.2.1 he)).resolve_right ne
  rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact (row_absent hg hd h.2.1 (block_pattern hv) he).elim
  · exact (a0 he).elim
  · obtain ⟨i4,i5⟩ := two _ _ _ (by simp [row]) he
    exact ⟨Or.inr i5,{g 3,g 4,g 0},by simp [layout],a0,g 4,mem_inter.mpr ⟨by simp,i4⟩⟩
  obtain ⟨i3,_⟩ := two _ _ _ (by simp [row]) he
  exact ⟨Or.inl i3,{g 3,g 4,g 0},by simp [layout],a0,g 3,mem_inter.mpr ⟨by simp,i3⟩⟩

theorem touched (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (_hc : ClassQ (swap g G)) (h : Valid O (swap g G) a)
    (sa : 0 < score (swap g G) a.1 a.2) (touch : ¬ a.1 ⊆ G) :
    score (swap g G) a.1 a.2 = 1 ∧ (g 3 ∈ a.2 ∨ g 5 ∈ a.2) := by
  obtain ⟨m,e,he,no,z,hz⟩ := witness hg hd h touch
  have p : (⟨e,z⟩ : Position α) ∈ positions (swap g G \ a.1) a.2 :=
    mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ he,no⟩,hz⟩
  have := card_pos.mpr ⟨_,p⟩
  unfold score at sa ⊢
  exact ⟨by omega,m⟩

theorem touched_at (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hc : ClassQ (swap g G)) (h : Valid O (swap g G) a)
    (sa : 0 < score (swap g G) a.1 a.2) (touch : ¬ a.1 ⊆ G)
    (hf : f ∈ G) (hh : g 3 ∈ f) (cc : g 5 ∈ f) :
    score (swap g G) a.1 a.2 = 1 ∧ f ∈ a.1 := by
  obtain ⟨one,inside⟩ := touched hg hd hc h sa touch
  refine ⟨one,?_⟩
  by_contra no
  obtain ⟨_,e,he,ne,z,hz⟩ := witness hg hd h touch
  have d : Defect O (swap g G) a e z :=
    ⟨h,one,mem_sdiff.mpr ⟨mem_union_left _ he,ne⟩,(mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  have ext : f ∈ swap g G \ a.1 := mem_sdiff.mpr ⟨mem_union_right _ hf,no⟩
  have eq : f = e := inside.elim (fun i => (d.unique ext hh i).1) (fun i => (d.unique ext cc i).1)
  obtain ⟨x,hx⟩ := touches he
  exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_verts_of_mem (eq ▸ hf) (mem_inter.mp hx).1)

end JSP621.Hinge
