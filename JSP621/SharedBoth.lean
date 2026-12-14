module
public import JSP621.SharedTable

/-! If a scored block contains both new arms then the old five-edge
copy is separated from every other edge by at most one point. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G H : System α} {a : Occ α}
  {p q z y u : α}
local notation "L" => swap g G
local notation "K" => old g G
local notation "D" => ({g 0,g 3,g 4} : Finset α)
local notation "E" => ({g 1,g 3,g 5} : Finset α)

theorem small_special {U : Finset α} (v : value unitCost H ≤ 2) : SharedSpecial H U := by
  left
  exact ⟨∅,by simp [Family],by simp [gap,excess,amount,total];omega,by simp⟩

theorem five_special {U : Finset α} {f : ℕ → α} (la : Label five H f) :
    SharedSpecial H U := by
  have tr : IsTransversal H (({0,2,5} : Finset ℕ).image f) := by
    intro e he
    rw [← la.eq] at he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := (show ∀ r ∈ five, (r ∩ {0,2,5}).Nonempty by decide) _ hr
    exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hi).1,
      mem_image_of_mem _ (mem_inter.mp hi).2⟩⟩
  have le := (tau_le_card tr).trans (card_image_le.trans
    (show ({0,2,5} : Finset ℕ).card ≤ 3 by decide))
  have ch : H.card = 5 := la.card.symm.trans (by decide)
  have vh : (verts H).card = 7 := la.points.symm.trans (by decide)
  by_cases hi : value unitCost H ≤ 2
  · exact small_special hi
  have := ordinary_value H
  exact Or.inr ⟨by omega,⟨five,by simp,f,la⟩,ch,la.five_compatible (by omega)⟩

theorem both (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (nt : T g ∉ G) (cf : CutFree K) (h3 : ∀ e ∈ L, e.card ≤ 3) (va : Valid L L a)
    (pos : 0 < score L a.1 a.2) (da : D ∈ a.1) (ea : E ∈ a.1) :
    SharedSpecial K (T g) := by
  obtain ⟨sub,n₀,n₁⟩ := restrict_block hg hd va
  have de : D ≠ E := by
    intro eq
    have : g 0 ∈ E := eq ▸ mem_insert_self _ _
    simp [hg.eq_iff] at this
  have na : ¬ D ⊆ a.2 := fun s => n₀ (s (mem_insert_self _ _))
  have nb : ¬ E ⊆ a.2 := fun s => n₁ (s (mem_insert_self _ _))
  obtain ⟨_,f,label⟩ := va.squash da ea na nb de
  have fill : T g ⊆ a.2 := by
    have p : g 3 ∈ a.2 := by
      by_contra h
      exact (hg.ne (by decide : (0 : Fin 6) ≠ 3)) (va.one_outside h3 da (by simp) n₀ (by simp) h)
    have q : g 4 ∈ a.2 := by
      by_contra h
      exact (hg.ne (by decide : (0 : Fin 6) ≠ 4)) (va.one_outside h3 da (by simp) n₀ (by simp) h)
    have r : g 5 ∈ a.2 := by
      by_contra h
      exact (hg.ne (by decide : (1 : Fin 6) ≠ 5)) (va.one_outside h3 ea (by simp) n₁ (by simp) h)
    simp [T,insert_subset_iff,p,q,r]
  have rowEq : (D ∪ E) ∩ a.2 = T g := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨h,hi⟩ := mem_inter.mp hx
      simp only [mem_union,mem_insert,mem_singleton] at h
      simp only [T,image_insert,image_singleton,mem_insert,mem_singleton]
      grind
    exact subset_inter (by simp [T,insert_subset_iff]) fill
  have rest : (a.1.erase D).erase E = G ∩ a.1 := by
    have noD : D ∉ G := fun h =>
      disjoint_left.mp hd (by simp [row] : g 0 ∈ row g) (mem_verts_of_mem h (mem_insert_self _ _))
    have noE : E ∉ G := fun h =>
      disjoint_left.mp hd (by simp [row] : g 1 ∈ row g) (mem_verts_of_mem h (mem_insert_self _ _))
    ext e
    simp only [mem_erase,mem_inter]
    have h : e ∈ a.1 → e = D ∨ e = E ∨ e ∈ G := by simpa only [mem_insert] using
      (show e ∈ a.1 → e ∈ insert D (insert E G) from fun h => sub h)
    grind
  rw [rowEq,rest] at label
  have ends : verts a.1 \ a.2 = {g 0,g 1} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset
      (mem_sdiff.mpr ⟨mem_verts_of_mem da (mem_insert_self _ _),n₀⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_verts_of_mem ea (mem_insert_self _ _),n₁⟩)))
    rw [va.end_count,card_pair (hg.ne (by decide))]
  have part : verts (insert (T g) (G ∩ a.1)) ⊆ a.2 := by
    rw [verts_insert]
    apply union_subset fill
    intro x hx
    by_contra out
    have xm := mem_sdiff.mpr ⟨verts_mono inter_subset_right hx,out⟩
    rw [ends] at xm
    exact disjoint_left.mp hd (show x ∈ row g by simp [row] at *;tauto)
      (verts_mono inter_subset_left hx)
  have all : G ⊆ a.1 := by
    by_contra no
    let U := insert (T g) (G ∩ a.1)
    have dis : Disjoint U (G \ a.1) :=
      disjoint_insert_left.mpr ⟨fun h => nt (mem_sdiff.mp h).1,
        disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2⟩
    have eq : U ∪ (G \ a.1) = K := by
      ext e
      simp only [U,old,mem_union,mem_insert,mem_inter,mem_sdiff]
      tauto
    have low := cf.2 _ _ (insert_nonempty _ _) (sdiff_nonempty.mpr no) dis eq
    have small := card_le_card (show verts U ∩ verts (G \ a.1) ⊆
        (positions (L \ a.1) a.2).image Sigma.snd by
      intro x hx
      obtain ⟨v,u⟩ := mem_inter.mp hx
      obtain ⟨e,he,xe⟩ := in_verts_iff.mp u
      exact mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨mem_sdiff.mpr
        ⟨mem_union_right _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩,
        mem_inter.mpr ⟨xe,part v⟩⟩,rfl⟩)
    have le := small.trans card_image_le
    change 2 ≤ (verts U ∩ verts (G \ a.1)).card at low
    unfold score at pos
    omega
  rw [inter_eq_left.mpr all] at label
  exact five_special label

end JSP621.Crown
