module
public import JSP621.FivePair
public import JSP621.FiveCompare

/-! The two ordinary comparison systems both save four units of
size. In the common-point case we retain the second port as a leaf
instead of inserting a binary constraint. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α} {w u v : α}
variable (a : FiveFrame N A g)
include a

theorem ports_in (i : ℕ) (hi : i ∈ seven) : g i ∈ verts N :=
  verts_mono a.sub (a.label.vertex ((show seven ⊆ verts five by decide) hi))

theorem size_le : size (model N A g) + 4 ≤ size N := by
  have ne : g 0 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have x := mem_verts_of_deg_pos (show 0 < deg (N \ A) (g 0) by rw [a.arm_deg (by decide)];decide)
  have sub : verts (model N A g) ⊆ (verts N).erase (g 3) := by
    have lab : ∀ i ∈ seven, i ≠ 3 → g i ∈ (verts N).erase (g 3) := fun i hi dif =>
      mem_erase.mpr ⟨pair_ne a hi (by decide) dif,ports_in a i hi⟩
    unfold model
    rw [verts_insert,verts_insert,Merge.support x ne]
    exact union_subset (insert_subset (lab _ (by decide) (by decide))
      (insert_subset (lab _ (by decide) (by decide))
      (singleton_subset_iff.mpr (lab _ (by decide) (by decide)))))
      (union_subset (insert_subset (lab _ (by decide) (by decide))
        (insert_subset (lab _ (by decide) (by decide))
        (singleton_subset_iff.mpr (lab _ (by decide) (by decide)))))
        (erase_subset_erase _ (verts_mono sdiff_subset)))
  have n := card_le_card sub
  rw [card_erase_of_mem (ports_in a 3 (by decide))] at n
  have p := card_pos.mpr (show (verts N).Nonempty from ⟨_,ports_in a 3 (by decide)⟩)
  let E := Merge.merged (N \ A) (g 0) (g 3)
  have m : E.card ≤ (N \ A).card := card_image_le
  have tm := card_insert_le (top g) (insert (bot g) E)
  change (model N A g).card ≤ _ at tm
  have := card_insert_le (bot g) E
  have := card_sdiff_add_card_eq_card a.sub
  have := a.card
  unfold size
  omega

theorem budget (val : value unitCost N = 3) (cl : ClassQ (model N A g)) :
    2 ≤ value unitCost (model N A g) := by
  have h := size_le a
  have := cost a cl
  unfold size at h
  rw [ordinary_value] at val ⊢
  omega

theorem lift_pair (hw : w ∉ verts A) (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    {U : Finset α} (cov : IsTransversal (pair N A g w) U) :
    IsTransversal (model N A g) (U.image (fold g)) := by
  have fix : ∀ i ∈ seven, i ≠ 3 → fold g (g i) = g i := fun _ hi dif =>
    if_neg (pair_ne a hi (by decide) dif)
  have wo : fold g w = w := if_neg (fun h : w = g 3 => hw (h.symm ▸ a.label.vertex (by decide)))
  intro e he
  rcases mem_insert.mp he with rfl|he
  · obtain ⟨p,hp⟩ := cov _ (mem_insert_self _ _)
    obtain ⟨pe,pu⟩ := mem_inter.mp hp
    refine ⟨fold g p,mem_inter.mpr ⟨?_,mem_image_of_mem _ pu⟩⟩
    simp only [mem_insert,mem_singleton] at pe
    rcases pe with rfl|rfl|rfl <;> rw [fix _ (by decide) (by decide)] <;> simp [top]
  rcases mem_insert.mp he with rfl|he
  · obtain ⟨p,hp⟩ := cov _ (mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨pe,pu⟩ := mem_inter.mp hp
    refine ⟨fold g p,mem_inter.mpr ⟨?_,mem_image_of_mem _ pu⟩⟩
    simp only [mem_insert,mem_singleton] at pe
    rcases pe with rfl|rfl|rfl <;> rw [fix _ (by decide) (by decide)] <;> simp [bot]
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  by_cases far : Disjoint d {g 0,g 3}
  · obtain ⟨p,hp⟩ := cov d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨hd,far⟩))))
    exact ⟨fold g p,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hp).1,
      mem_image_of_mem _ (mem_inter.mp hp).2⟩⟩
  have eq : d = {g 0,w,u} ∨ d = {g 3,w,v} := by
    obtain ⟨p,pd,ph⟩ := not_disjoint_iff.mp far
    simp only [mem_insert,mem_singleton] at ph
    rcases ph with rfl|rfl
    · exact Or.inl ((a.arm (i:=0) (by decide)).unique ⟨hd,pd⟩ ⟨hf,by simp⟩)
    exact Or.inr ((a.arm (i:=3) (by decide)).unique ⟨hd,pd⟩ ⟨hl,by simp⟩)
  obtain ⟨p,hp⟩ := cov _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  obtain ⟨pe,pu⟩ := mem_inter.mp hp
  refine ⟨fold g p,mem_inter.mpr ⟨?_,mem_image_of_mem _ pu⟩⟩
  change fold g p ∈ d.image (fold g)
  have th : fold g (g 3) = g 0 := if_pos rfl
  have ze := fix 0 (by decide) (by decide)
  simp only [mem_insert,mem_singleton] at pe
  rcases eq with rfl|rfl <;> rcases pe with rfl|rfl|rfl <;>
    simp only [image_insert,image_singleton,mem_insert,mem_singleton,th,ze,wo] <;> tauto

theorem pair_size (hw : w ∉ verts A) (hu : u ∉ verts A) (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A) :
    size (pair N A g w) + 4 ≤ size N := by
  let D := del (N \ A) {g 0,g 3}
  have nw := mem_verts_of_mem (mem_sdiff.mp hf).1 (show w ∈ ({g 0,w,u} : Finset α) by simp)
  have sub : verts (pair N A g w) ⊆ verts N := by
    unfold pair
    rw [verts_insert,verts_insert,verts_insert]
    have p := ports_in a
    exact union_subset (insert_subset (p _ (by decide))
      (insert_subset (p _ (by decide)) (singleton_subset_iff.mpr (p _ (by decide)))))
      (union_subset (insert_subset (p _ (by decide))
        (insert_subset (p _ (by decide)) (singleton_subset_iff.mpr (p _ (by decide)))))
        (union_subset (insert_subset (p _ (by decide))
          (insert_subset (p _ (by decide)) (singleton_subset_iff.mpr nw)))
          (verts_mono ((del_subset _ _).trans sdiff_subset))))
  have diff : ({g 0,w,u} : Finset α) ≠ {g 3,w,v} := by
    intro eq
    have first : g 3 ∈ ({g 0,w,u} : Finset α) := by rw [eq];simp
    exact hu (by
      have n30 : g 3 ≠ g 0 := pair_ne a (by decide) (by decide) (by decide)
      have n3w : g 3 ≠ w := fun h => hw (h ▸ a.label.vertex (by decide))
      have e : g 3 = u := by simpa [n30,n3w] using first
      exact e ▸ a.label.vertex (by decide))
  have fe : ({g 0,w,u} : Finset α) ∈ (N \ A) \ D := mem_sdiff.mpr ⟨hf,
    fun h => disjoint_left.mp (mem_filter.mp h).2 (by simp : g 0 ∈ ({g 0,w,u} : Finset α)) (by simp)⟩
  have le : ({g 3,w,v} : Finset α) ∈ (N \ A) \ D := mem_sdiff.mpr ⟨hl,
    fun h => disjoint_left.mp (mem_filter.mp h).2 (by simp : g 3 ∈ ({g 3,w,v} : Finset α)) (by simp)⟩
  have k := card_le_card (insert_subset fe (singleton_subset_iff.mpr le))
  rw [card_pair diff] at k
  have m : (pair N A g w).card ≤ D.card + 3 := by
    let Q := insert ({g 3,g 0,w} : Finset α) D
    let L := insert (bot g) Q
    have first : Q.card ≤ D.card + 1 := card_insert_le _ _
    have second : L.card ≤ Q.card + 1 := card_insert_le _ _
    exact (card_insert_le (top g) L).trans (by omega)
  have := card_sdiff_add_card_eq_card (show D ⊆ N \ A from del_subset _ _)
  have := card_sdiff_add_card_eq_card a.sub
  have := card_le_card sub
  have := a.card
  unfold size
  omega

theorem pair_budget (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (val : value unitCost N = 3) (cl : ClassQ (pair N A g w)) :
    2 ≤ value unitCost (pair N A g w) := by
  obtain ⟨U,tu,_⟩ := exists_tauSet cl.1.edges_nonempty
  have le : tau N ≤ tau (pair N A g w) + 1 := by
    rw [← tu.2]
    exact (comparison a (lift_pair a hw hf hl tu.1)).trans (Nat.add_le_add_right card_image_le 1)
  have sz := pair_size a hw hu hf hl
  unfold size at sz
  rw [ordinary_value] at val ⊢
  omega
end JSP621.Score.Five
