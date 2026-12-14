module
public import JSP621.ColumnEdit

/-! Charge exactly the positions not replaced by the new constraint. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
variable (m : ColumnEdit H N A g K X E i j)
include m

theorem pay_edge (hc : C ∈ comps K) (xc : x ∈ verts C) {Y : System α} (xy : X ∉ Y) :
    deg (T \ Y) x + (if x ∈ P j then 1 else 0) ≤ deg (C \ Y) x + fee x := by
  have cs := isClosedIn_of_mem_comps hc
  have old : deg (L \ Y) x ≤ deg ((C \ Y).erase X) x + deg F x := by
    have s : (L \ Y).filter (x ∈ ·) ⊆ ((C \ Y).erase X).filter (x ∈ ·) ∪ (F).filter (x ∈ ·) := by
      intro e he
      obtain ⟨he,xe⟩ := mem_filter.mp he
      obtain ⟨el,ey⟩ := mem_sdiff.mp he
      by_cases ek : e ∈ K
      · have ne : e ≠ X := fun eq => m.fresh (eq ▸ mem_insert_of_mem (mem_of_mem_erase el))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_sdiff.mpr
          ⟨cs.2 _ ek (not_disjoint_iff.mpr ⟨_,xe,xc⟩),ey⟩⟩,xe⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨el,ek⟩,xe⟩)
    exact (card_le_card s).trans (card_union_le _ _)
  have le : deg (T \ Y) x ≤ deg (L \ Y) x + if x ∈ E then 1 else 0 := by
    have sub : T \ Y ⊆ insert E (L \ Y) := by
      intro e he
      by_cases eq : e = E
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,(mem_sdiff.mp he).1⟩,
        (mem_sdiff.mp he).2⟩)
    apply (E757.deg_mono sub x).trans
    unfold deg
    rw [filter_insert]
    split
    · exact card_insert_le ..
    exact le_rfl
  have paid : deg ((C \ Y).erase X) x + (if x ∈ X then 1 else 0) ≤ deg (C \ Y) x := by
    split
    · rename_i hx
      have xk := m.kept.mpr (ne_empty_of_mem hx)
      have xm : X ∈ C \ Y := mem_sdiff.mpr ⟨cs.2 _ xk (not_disjoint_iff.mpr ⟨_,hx,xc⟩),xy⟩
      unfold deg
      rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨xm,hx⟩)]
    exact E757.deg_mono (erase_subset _ _) x
  unfold charge unpaid
  by_cases three : X.card = 3
  · have em : E = ∅ := m.removed.resolve_right (fun h => by omega)
    have take : x ∈ P j → x ∈ X := fun h => m.full three h
    subst E
    by_cases xp : x ∈ P j
    · simp [three,xp,take xp] at le paid ⊢
      omega
    simp [three,xp] at le ⊢
    omega
  by_cases xp : x ∈ P j <;> by_cases xe : x ∈ E <;> by_cases xx : x ∈ X <;>
    simp [three,xp,xe,xx] at le paid ⊢ <;> omega

theorem charge_deg (hc : C ∈ comps K) (xc : x ∈ verts C) (xa : x ∉ verts A) :
    deg J x ≤ deg C x + fee x := by
  have r := m.fold_deg (Y:=∅) (Subset.refl _) xa (by simp)
  have t := m.pay_edge hc xc (Y:=∅) (by simp)
  simp only [sdiff_empty] at r t
  exact r.trans t

theorem lifted (hc : C ∈ comps K) (old : b.1 ⊆ T) (vb : Valid C C b)
    (no : g 0 ∉ b.2) : 3 ≤ (positions (C \ b.1) b.2).card + ∑ x ∈ b.2, fee x := by
  have a := m.col.toFiveFrame
  have hx := mem_verts_of_deg_pos (show 0 < deg (N \ A) (g 0) by
    rw [a.arm_deg (by decide)];decide)
  have sub := old.trans (del_subset _ _)
  obtain ⟨U,vu,back⟩ := model_occ (model_old_linear a) m.foldedLin hx
    (pair_ne a (by decide) (by decide) (by decide)) (a:=b) ⟨sub,sub,vb.2.2⟩ no
  have bd : U ⊆ J := by
    intro e he
    have en := vu.1 he
    refine mem_filter.mpr ⟨(mem_sdiff.mp en).1,disjoint_singleton_right.mpr ?_⟩
    intro hit
    have imageU : U.image (Finset.image (fold g)) = b.1 := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · intro e eh
        obtain ⟨f,hf,rfl⟩ := mem_image.mp (sub eh)
        exact mem_image_of_mem _ (back f hf eh)
      exact card_image_le.trans (vu.six.trans vb.six.symm).le
    have ee := old (imageU ▸ mem_image_of_mem (Finset.image (fold g)) he :
      e.image (fold g) ∈ b.1)
    have ib : g i ∈ bot g := (m.col.bottom_arms
      (by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide : i ∈ ({4,5} : Finset ℕ))).2.1
    exact disjoint_left.mp (mem_filter.mp ee).2 (mem_image.mpr ⟨_,hit,ite_eq_right
      (pair_ne a ((show rim ⊆ seven by decide) m.ir) (by decide)
       (by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide))⟩) ib
  have high := m.host.rim g a i m.ir (U,b.2) ⟨bd,bd,vu.2.2⟩
  change 3 ≤ (positions (J \ U) b.2).card at high
  rw [incidence_degree] at high
  rw [incidence_degree,← sum_add_distrib]
  refine high.trans (sum_le_sum fun x xb => ?_)
  have xa : x ∉ verts A := by
    intro ha
    have := low_at a ha
    have := vu.degree xb
    omega
  have xy : X ∉ b.1 := fun t => m.fresh (mem_insert_of_mem (old t))
  apply le_trans _ (m.pay_edge hc (vb.support xb) xy)
  apply m.fold_deg sdiff_subset xa
  intro e he hb
  by_contra ne
  exact (mem_sdiff.mp he).2 (back _ (mem_sdiff.mpr
    ⟨(del_subset _ _) (mem_sdiff.mp he).1,ne⟩) hb)

end JSP621.Score.ColumnEdit
