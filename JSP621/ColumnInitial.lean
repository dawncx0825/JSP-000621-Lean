module
public import JSP621.ColumnReduce

/-! For the upper row alone, a strict improvement on the elementary
cover bound would force a large value in its critical reduction. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Obstruction FiveFrame Five
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}

local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g

theorem initial_edit (d : CleanColumn N A g) (h : FiveHost H N A)
    (ne : tau G + 3 ≠ tau N) :
    ∃ K, ColumnEdit H N A g K ∅ ∅ 4 5 ∧
      6 * value unitCost K ≥ 30 + 12 * (((T) \ K).card : ℤ) +
        12 * (if V ∈ K then 0 else 1) := by
  have ng : ∅ ∉ G := fun he => by
    have := (d.linear h).card3 _ he
    rw [card_empty] at this
    omega
  obtain ⟨K,ks,tk,ck⟩ := reduce_critical (H:=G) (fun _ he =>
    card_pos.mp (by rw [(d.linear h).card3 _ he];decide))
  refine ⟨K,⟨d,h,by decide,empty_subset _,ng,Or.inl rfl,?_,?_,?_,?_,ck,?_⟩,?_⟩
  · simp
  · simp
  · exact iff_of_false (fun hit => ng (ks hit)) (fun bad => bad rfl)
  · rw [erase_eq_of_notMem ng]
    exact ks.trans (subset_insert _ _)
  · intro k hk
    simp only [columnOrd,card_empty,OfNat.zero_ne_ofNat,ite_false]
    exact (d.ordinary h hk).sub (erase_subset_erase _ ks)
  have pts := card_le_card (verts_mono ks)
  have len := card_sdiff_add_card_inter (T) K
  have cnt : K.card + ((T) \ K).card + (if V ∈ K then 0 else 1) ≤ (G).card := by
    rw [core,card_insert_of_notMem d.no_top]
    split
    · have le := (card_le_card (show K ⊆ insert V (T ∩ K) from fun _ he =>
        mem_insert.mpr ((mem_insert.mp (ks he)).imp_right (fun et => mem_inter.mpr ⟨et,he⟩)))).trans
          (card_insert_le _ _)
      omega
    next nv =>
      have le := card_le_card (show K ⊆ T ∩ K from fun _ he =>
        mem_inter.mpr ⟨(mem_insert.mp (ks he)).resolve_left (fun q => nv (q ▸ he)),he⟩)
      omega
  have := d.tau_lower h
  have val := d.value_core h
  rw [ordinary_value] at val ⊢
  split_ifs at * <;> omega

end JSP621.Score.CleanColumn
