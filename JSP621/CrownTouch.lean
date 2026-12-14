module
public import JSP621.Crown
public import JSP621.HingePattern
public import JSP621.MixedEnds

/-! In a centered expansion the leaf edge is absent from every
block. A block using either arm has the common centre in its
interior. An intact one must use both arms. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G O : System α} {a : Occ α}
local notation "M" => swap g G

private theorem restrict_block (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (h : Valid O M a) :
    a.1 ⊆ insert {g 0,g 3,g 4} (insert {g 1,g 3,g 5} G) ∧
    g 0 ∉ a.2 ∧ g 1 ∉ a.2 := by
  have hv : Valid M M a := ⟨h.2.1,h.2.1,h.2.2⟩
  have fresh : ∀ x ∈ row g, ∀ e ∈ G, x ∉ e := fun _ hx _ he xe =>
    disjoint_left.mp hd hx (mem_verts_of_mem he xe)
  have rowSub : ∀ e ∈ a.1, e ∈ R g ∨ e ∈ G := fun _ he => mem_union.mp (h.2.1 he)
  have no : ({g 2,g 0,g 1} : Finset α) ∉ a.1 := by
    intro tab
    have only : ∀ e ∈ a.1, g 2 ∈ e → e = {g 2,g 0,g 1} := by
      intro e he xe
      have hr := (rowSub _ he).resolve_right fun eg => fresh _ (by simp [row]) _ eg xe
      rw [layout,mem_insert,mem_insert,mem_singleton] at hr
      rcases hr with eq|rfl|rfl
      · exact eq
      · simp [hg.eq_iff] at xe
      simp [hg.eq_iff] at xe
    have le : deg a.1 (g 2) ≤ 1 := card_le_one.mpr (fun _ he _ hf =>
      (only _ (mem_filter.mp he).1 (mem_filter.mp he).2).trans
        (only _ (mem_filter.mp hf).1 (mem_filter.mp hf).2).symm)
    have bound : ∀ x ∈ ({g 2,g 0,g 1} : Finset α), deg a.1 x ≤ 2 := by
      intro x hx
      have xr : x ∈ row g := by
        simp only [mem_insert,mem_singleton,row,image_insert,image_singleton] at hx ⊢
        tauto
      have sub : a.1.filter (x ∈ ·) ⊆ R g := fun _ he =>
        (rowSub _ (mem_filter.mp he).1).resolve_right fun eg =>
          fresh _ xr _ eg (mem_filter.mp he).2
      have strict : a.1.filter (x ∈ ·) ⊂ R g := by
        refine ⟨sub,fun rev => ?_⟩
        have hx0 := (mem_filter.mp (rev (show {g 0,g 3,g 4} ∈ R g by simp [layout]))).2
        have hx1 := (mem_filter.mp (rev (show {g 1,g 3,g 5} ∈ R g by simp [layout]))).2
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> simp [hg.eq_iff] at hx0 hx1
      have := (card_lt_card strict).trans_eq (cardR hg)
      unfold deg
      omega
    have := (Hinge.block_pattern hv _ tab bound).1 (g 2) (by simp)
    omega
  have old : a.1 ⊆ insert {g 0,g 3,g 4} (insert {g 1,g 3,g 5} G) := by
    intro e he
    have hs := h.2.1 he
    rw [swap_eq,Leaf.swap] at hs
    exact (mem_insert.mp hs).resolve_left fun eq => no (eq ▸ he)
  have small : ∀ x ∈ ({g 0,g 1} : Finset α), x ∉ a.2 := by
    intro x hx hi
    have d := (show Valid O a.1 a from ⟨h.1,Subset.refl _,h.2.2⟩).degree hi
    have le : deg a.1 x ≤ 1 := by
      have xr : x ∈ row g := by
        simp only [mem_insert,mem_singleton,row,image_insert,image_singleton] at hx ⊢
        tauto
      have only : ∀ e ∈ a.1.filter (x ∈ ·),
          e = if x = g 0 then {g 0,g 3,g 4} else {g 1,g 3,g 5} := by
        intro e he
        obtain ⟨he,xe⟩ := mem_filter.mp he
        have hr := old he
        simp only [mem_insert] at hr
        rcases hr with rfl|rfl|eg
        · simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> simp [hg.eq_iff] at xe ⊢
        · simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> simp [hg.eq_iff] at xe ⊢
        exact (fresh _ xr _ eg xe).elim
      exact card_le_one.mpr fun _ he _ hf => (only _ he).trans (only _ hf).symm
    omega
  exact ⟨old,small _ (by simp),small _ (by simp)⟩

theorem touched (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hc : ∀ e ∈ M, e.card ≤ 3) (h : Valid O M a) (touch : ¬ a.1 ⊆ G) : g 3 ∈ a.2 := by
  obtain ⟨s,x,y⟩ := restrict_block hg hd h
  obtain ⟨e,he,no⟩ := not_subset.mp touch
  have m := s he
  simp only [mem_insert] at m
  by_contra bad
  rcases m with rfl|rfl|eg
  · have eq := h.one_outside hc he (by simp) x (by simp) bad
    simp [hg.eq_iff] at eq
  · have eq := h.one_outside hc he (by simp) y (by simp) bad
    simp [hg.eq_iff] at eq
  exact no eg

theorem intact (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hc : ∀ e ∈ M, e.card ≤ 3) (h : Valid O M a) (touch : ¬ a.1 ⊆ G)
    (sa : score M a.1 a.2 = 2) : verts a.1 \ a.2 = {g 0,g 1} ∧ {g 3,g 4,g 5} ⊆ a.2 := by
  obtain ⟨_,x,y⟩ := restrict_block hg hd h
  have c := touched hg hd hc h touch
  have hf : ({g 0,g 3,g 4} : Finset α) ∈ a.1 :=
    (h.intact_iff sa (by simp [swap,layout])).mpr (not_disjoint_iff.mpr ⟨g 3,by simp,c⟩)
  have hj : ({g 1,g 3,g 5} : Finset α) ∈ a.1 :=
    (h.intact_iff sa (by simp [swap,layout])).mpr (not_disjoint_iff.mpr ⟨g 3,by simp,c⟩)
  have hv : Valid M M a := ⟨h.2.1,h.2.1,h.2.2⟩
  refine ⟨Eq.symm (eq_of_subset_of_card_le (insert_subset
    (mem_sdiff.mpr ⟨mem_verts_of_mem hf (by simp),x⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_verts_of_mem hj (by simp),y⟩))) ?_),
    insert_subset c (insert_subset ?_ (singleton_subset_iff.mpr ?_))⟩
  · rw [hv.end_count,card_pair (show g 0 ≠ g 1 by simp [hg.eq_iff])]
  · by_contra no
    have eq := h.one_outside hc hf (by simp) x (by simp) no
    simp [hg.eq_iff] at eq
  by_contra no
  have eq := h.one_outside hc hj (by simp) y (by simp) no
  simp [hg.eq_iff] at eq

end JSP621.Crown
