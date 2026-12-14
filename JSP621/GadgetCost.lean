module
public import JSP621.Gadget

/-! Exact transversal cost and essentiality of the three columns of
the replacement. These are independent of any sparsity assumption. -/
@[expose] public section
namespace JSP621.Gadget
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {g : Fin 9 → α} {H K : System α} {S : Finset α}

def C (g : Fin 9 → α) := (({{0,3,6},{1,4,7},{2,5,8}} : System (Fin 9))).image (Finset.image g)

theorem layout (g : Fin 9 → α) : R g = insert (A g) (insert (B g) (C g)) := by
  simp only [A,B,C,R,grid,image_insert]

theorem layoutC (g : Fin 9 → α) : C g = {{g 0,g 3,g 6},{g 1,g 4,g 7},{g 2,g 5,g 8}} := by
  simp only [C,image_insert,image_singleton]

theorem v_eq (g : Fin 9 → α) : V g = {g 0,g 1,g 2,g 3,g 4,g 5} := by
  simp only [V,A,B,image_insert,image_singleton,insert_union,singleton_union]

theorem t_eq (g : Fin 9 → α) : T g = {g 6,g 7,g 8} := by
  simp only [T,image_insert,image_singleton]

theorem c_sub (g : Fin 9 → α) : C g ⊆ R g := by
  rw [layout]; exact (subset_insert _ _).trans (subset_insert _ _)

theorem internal_two (hg : Function.Injective g) (ht : IsTransversal (R g) S) :
    2 ≤ (S ∩ V g).card := by
  obtain ⟨x,hx⟩ := ht _ (rows g).1
  obtain ⟨y,hy⟩ := ht _ (rows g).2
  have h : Disjoint (A g) (B g) := by
    rw [A,B,disjoint_iff_inter_eq_empty,← image_inter _ _ hg,
      show (({0,1,2} ∩ {3,4,5}) : Finset (Fin 9)) = ∅ by decide,image_empty]
  obtain ⟨hx,hxs⟩ := mem_inter.mp hx
  obtain ⟨hy,hys⟩ := mem_inter.mp hy
  have ne : x ≠ y := fun he => disjoint_left.mp h hx (he ▸ hy)
  have hs : ({x,y} : Finset α) ⊆ S ∩ V g := insert_subset (mem_inter.mpr
    ⟨hxs,mem_union_left _ hx⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hys,mem_union_right _ hy⟩))
  simpa [card_pair ne] using card_le_card hs

theorem internal_three (hg : Function.Injective g) (ht : IsTransversal (C g) S)
    (hn : Disjoint (T g) S) : 3 ≤ (S ∩ V g).card := by
  have h : ∀ e ∈ C g, ∃ z ∈ e, z ∈ S ∩ V g := by
    intro e he
    obtain ⟨z,hz⟩ := ht e he
    obtain ⟨he',hs⟩ := mem_inter.mp hz
    have hv : z ∈ V g ∪ T g := by
      rw [v_eq,t_eq]
      rw [layoutC,mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [mem_insert,mem_union,mem_singleton] at he' ⊢ <;> tauto
    exact ⟨z,he',mem_inter.mpr ⟨hs,(mem_union.mp hv).resolve_right (disjoint_right.mp hn hs)⟩⟩
  rw [layoutC] at h
  obtain ⟨x,hx,hxs⟩ := h _ (mem_insert_self _ _)
  obtain ⟨y,hy,hys⟩ := h _ (mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨z,hz,hzs⟩ := h _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have dif : ∀ i j : Fin 9, i ≠ j → g i ≠ g j := fun _ _ he h => he (hg h)
  simp only [mem_insert,mem_singleton] at hx hy hz
  have sep : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> exact ⟨dif _ _ (by decide),dif _ _ (by decide),dif _ _ (by decide)⟩
  have hs := card_le_card (insert_subset hxs (insert_subset hys (singleton_subset_iff.mpr hzs)))
  rw [card_insert_of_notMem (by simp [sep]),card_pair sep.2.2] at hs
  omega

theorem cover (g : Fin 9 → α) : IsTransversal (R g) {g 0,g 1,g 5} := by
  intro e he
  simp only [layout,layoutC,A,B,image_insert,image_singleton,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact ⟨g 0,by simp⟩
  · exact ⟨g 5,by simp⟩
  · exact ⟨g 0,by simp⟩
  · exact ⟨g 1,by simp⟩
  exact ⟨g 5,by simp⟩

theorem cover_miss (g : Fin 9 → α) {e : Finset α} (he : e ∈ C g) :
    ∃ U : Finset α, U.card ≤ 2 ∧ IsTransversal ((R g).erase e) U := by
  rw [layoutC,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · refine ⟨{g 1,g 5},card_le_two,?_⟩
    intro f hf
    obtain ⟨n,hm⟩ := mem_erase.mp hf
    simp only [layout,layoutC,A,B,image_insert,image_singleton,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|h|rfl|rfl
    · exact ⟨g 1,by simp⟩
    · exact ⟨g 5,by simp⟩
    · exact (n h).elim
    · exact ⟨g 1,by simp⟩
    exact ⟨g 5,by simp⟩
  · refine ⟨{g 0,g 5},card_le_two,?_⟩
    intro f hf
    obtain ⟨n,hm⟩ := mem_erase.mp hf
    simp only [layout,layoutC,A,B,image_insert,image_singleton,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|h|rfl
    · exact ⟨g 0,by simp⟩
    · exact ⟨g 5,by simp⟩
    · exact ⟨g 0,by simp⟩
    · exact (n h).elim
    exact ⟨g 5,by simp⟩
  refine ⟨{g 0,g 4},card_le_two,?_⟩
  intro f hf
  obtain ⟨n,hm⟩ := mem_erase.mp hf
  simp only [layout,layoutC,A,B,image_insert,image_singleton,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|h
  · exact ⟨g 0,by simp⟩
  · exact ⟨g 4,by simp⟩
  · exact ⟨g 0,by simp⟩
  · exact ⟨g 4,by simp⟩
  exact (n h).elim

theorem erase_internal (hd : Disjoint (V g) (verts H)) (ht : IsTransversal H S) :
    IsTransversal H (S \ V g) := by
  intro e he
  obtain ⟨x,hx⟩ := ht _ he
  obtain ⟨hx,hxs⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hxs,disjoint_right.mp hd (mem_verts_of_mem he hx)⟩⟩⟩

theorem exact_cost (hg : Function.Injective g) (hd : Disjoint (V g) (verts H))
    (hne : ∀ e ∈ H, e.Nonempty) (hu : ∀ z ∈ T g, ¬ Available H z) :
    tau (R g ∪ H) = tau H + 3 := by
  obtain ⟨U,hU,_⟩ := exists_tauSet hne
  have tr : IsTransversal (R g ∪ H) ({g 0,g 1,g 5} ∪ U) := by
    intro e he
    exact (mem_union.mp he).elim (isTransversal_mono subset_union_left (cover g) e)
      (isTransversal_mono subset_union_right hU.1 e)
  have ne : ∀ e ∈ R g ∪ H, e.Nonempty := by
    intro e he
    obtain ⟨z,hz⟩ := tr _ he
    exact ⟨z,(mem_inter.mp hz).1⟩
  apply le_antisymm
  · apply (tau_le_card tr).trans
    apply (card_union_le _ _).trans
    have := card_insert_le (g 0) {g 1,g 5}
    have := card_insert_le (g 1) {g 5}
    have := card_singleton (g 5)
    have := hU.2
    omega
  obtain ⟨S,hS,_⟩ := exists_tauSet ne
  have old := erase_internal hd (S := S) (fun _ he => hS.1 _ (mem_union_right _ he))
  have new : IsTransversal (R g) S := fun _ he => hS.1 _ (mem_union_left _ he)
  have := internal_two hg new
  have := hS.2
  have := card_sdiff_add_card_inter S (V g)
  have := tau_le_card old
  by_contra! bad
  have no : Disjoint (T g) S := disjoint_left.mpr fun z hz hs =>
    hu z hz ⟨_,⟨old,by omega⟩,mem_sdiff.mpr ⟨hs,disjoint_right.mp (disjoint hg) hz⟩⟩
  have := internal_three hg (S := S) (fun _ he => new _ (c_sub g he)) no
  omega

theorem essential (hne : ∀ e ∈ H, e.Nonempty) (hk : K ⊆ R g ∪ H)
    (ht : tau K = tau H + 3) : C g ⊆ K := by
  intro e he
  by_contra hn
  obtain ⟨U,hU,hu⟩ := cover_miss g he
  obtain ⟨S,hS,_⟩ := exists_tauSet hne
  have tr : IsTransversal K (U ∪ S) := by
    intro a ha
    rcases mem_union.mp (hk ha) with hm|hm
    · exact isTransversal_mono subset_union_left hu _ (mem_erase.mpr ⟨fun h => hn (h ▸ ha),hm⟩)
    exact isTransversal_mono subset_union_right hS.1 _ hm
  have := tau_le_card tr
  have := card_union_le U S
  have := hS.2
  omega
end JSP621.Gadget
