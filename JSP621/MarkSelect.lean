module
public import JSP621.MarkForm

/-! At most three reserved pairs cannot contain both alternatives
on every marked triple. Otherwise their union would equal each
triple, leaving just one mark. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {M O : System α} {J : Finset α → Finset α}

theorem Reserved.select (r : Reserved M O J) (three : ∀ e ∈ M, e.card = 3)
    (few : M.card ≤ 3) (non : M.Nonempty) :
    ∃ e ∈ M, ∃ b c h, b ≠ c ∧ h ≠ b ∧ h ≠ c ∧ e = {h,b,c} ∧
      J e = {b,c} ∧ {h,c} ∉ M.image J := by
  by_contra no
  have cover : ∀ e ∈ M, e = verts (M.image J) ∧ 3 ≤ M.card := by
    intro e he
    obtain ⟨sub,num,_⟩ := r.2 e he
    obtain ⟨b,c,bc,j⟩ := card_eq_two.mp num
    have diff := card_sdiff_add_card_eq_card sub
    obtain ⟨h,single⟩ := card_eq_one.mp
      (show (e \ J e).card = 1 by rw [three _ he] at diff;omega)
    have hno := (mem_sdiff.mp (show h ∈ e \ J e by rw [single];simp)).2
    rw [j,mem_insert,mem_singleton,not_or] at hno
    have eq : e = {h,b,c} := by
      have := sdiff_union_of_subset sub
      rw [single,j,singleton_union] at this
      exact this.symm
    have hc : ({h,c} : Finset α) ∈ M.image J := by
      by_contra bad
      exact no ⟨e,he,b,c,h,bc,hno.1,hno.2,eq,j,bad⟩
    have hb : ({h,b} : Finset α) ∈ M.image J := by
      by_contra bad
      exact no ⟨e,he,c,b,h,bc.symm,hno.2,hno.1,by rw [eq,pair_comm b c],
        by rw [j,pair_comm b c],bad⟩
    have bj : ({b,c} : Finset α) ∈ M.image J := j ▸ mem_image_of_mem J he
    have low : ({({b,c} : Finset α),{h,c},{h,b}} : System α) ⊆ M.image J :=
      insert_subset bj (insert_subset hc (singleton_subset_iff.mpr hb))
    have cnt : ({({b,c} : Finset α),{h,c},{h,b}} : System α).card = 3 := by
      have avoid : h ∉ ({b,c} : Finset α) := by simp [hno.1,hno.2]
      have n1 : ({b,c} : Finset α) ≠ {h,c} := fun e => avoid (e.symm ▸ mem_insert_self _ _)
      have n2 : ({b,c} : Finset α) ≠ {h,b} := fun e => avoid (e.symm ▸ mem_insert_self _ _)
      have n3 : ({h,c} : Finset α) ≠ {h,b} := by
        intro same
        have hi : c ∈ ({h,b} : Finset α) := same ▸ (show c ∈ ({h,c} : Finset α) by simp)
        simp [Ne.symm hno.2,bc.symm] at hi
      simp [n1,n2,n3]
    have high := (card_le_card low).trans card_image_le
    have same := eq_of_subset_of_card_le low (card_image_le.trans (few.trans cnt.ge))
    rw [cnt] at high
    refine ⟨?_,high⟩
    rw [eq,← same]
    ext z
    simp [verts]
  obtain ⟨e,he⟩ := non
  have one : M.card ≤ 1 := card_le_one.mpr fun f hf l hl =>
    (cover f hf).1.trans (cover l hl).1.symm
  have := (cover e he).2
  omega

end JSP621.Score
