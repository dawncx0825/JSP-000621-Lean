module
public import JSP621.TriplePlan
public import JSP621.MixedEnds

/-! For a simple retained demand, a minimum touching the demand
must use every exterior contact if the cut has size at most one. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G C : System α}
  {a : Occ α} {T U V W f : Finset α} {u h l : α}
namespace Simple

theorem cut (s : C ⊆ G) (ne : ∀ e ∈ C, e.Nonempty)
    (cr : Critical (insert T C)) (nt : T ∉ C)
    (ts : T ⊆ W) (cs : verts C ⊆ W)
    (one : (verts (G \ C) ∩ W).card ≤ 1)
    (minU : IsTauSet G U) (hit : (T ∩ U).Nonempty) :
    (U ∩ W).card = tau C + 1 ∧ (verts (G \ C) ∩ W).card = 1 ∧
      verts (G \ C) ∩ W ⊆ U := by
  have tr : IsTransversal (insert T C) (U ∩ W) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · obtain ⟨x,hx⟩ := hit
      obtain ⟨xt,xu⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨xt,mem_inter.mpr ⟨xu,ts xt⟩⟩⟩
    obtain ⟨x,hx⟩ := minU.1 e (s he)
    obtain ⟨xe,xu⟩ := mem_inter.mp hx
    exact ⟨x,mem_inter.mpr ⟨xe,mem_inter.mpr ⟨xu,cs (mem_verts_of_mem he xe)⟩⟩⟩
  have lt := cr T (mem_insert_self _ _)
  rw [erase_insert nt] at lt
  have lo := lt.trans_le (tau_le_card tr)
  obtain ⟨B,hb,_⟩ := exists_tauSet ne
  let Y := verts (G \ C) ∩ W
  have tr' : IsTransversal G ((U \ W) ∪ B ∪ (Y ∩ U)) := by
    intro e he
    by_cases ec : e ∈ C
    · obtain ⟨x,hx⟩ := hb.1 e ec
      exact ⟨x,inter_subset_inter (Subset.refl _) (subset_union_right.trans subset_union_left) hx⟩
    obtain ⟨x,hx⟩ := minU.1 e he
    obtain ⟨xe,xu⟩ := mem_inter.mp hx
    refine ⟨x,mem_inter.mpr ⟨xe,?_⟩⟩
    by_cases xw : x ∈ W
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr
        ⟨mem_verts_of_mem (mem_sdiff.mpr ⟨he,ec⟩) xe,xw⟩,xu⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨xu,xw⟩))
  have up := (tau_le_card tr').trans (card_union_le _ _)
  have := card_union_le (U \ W) B
  have := card_sdiff_add_card_inter U W
  have := minU.2
  have := hb.2
  have := card_le_card (show Y ∩ U ⊆ Y from inter_subset_left)
  change Y.card ≤ 1 at one
  change _ ∧ Y.card = 1 ∧ Y ⊆ U
  refine ⟨by omega,by omega,?_⟩
  exact (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
    (show Y.card ≤ (Y ∩ U).card by omega)))

theorem splice (s : C ⊆ G) (ne : ∀ e ∈ C, e.Nonempty)
    (cr : Critical (insert T C)) (nt : T ∉ C)
    (ts : T ⊆ W) (cs : verts C ⊆ W)
    (one : (verts (G \ C) ∩ W).card ≤ 1)
    (minU : IsTauSet G U) (hitU : (T ∩ U).Nonempty)
    (minV : IsTauSet G V) (hitV : (T ∩ V).Nonempty) :
    IsTauSet G ((V \ W) ∪ (U ∩ W)) := by
  obtain ⟨cu,_,all⟩ := cut s ne cr nt ts cs one minU hitU
  obtain ⟨cv,_,_⟩ := cut s ne cr nt ts cs one minV hitV
  have tr : IsTransversal G ((V \ W) ∪ (U ∩ W)) := by
    intro e he
    by_cases ec : e ∈ C
    · obtain ⟨x,hx⟩ := minU.1 e he
      obtain ⟨xe,xu⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨xe,mem_union_right _
        (mem_inter.mpr ⟨xu,cs (mem_verts_of_mem ec xe)⟩)⟩⟩
    obtain ⟨x,hx⟩ := minV.1 e he
    obtain ⟨xe,xv⟩ := mem_inter.mp hx
    refine ⟨x,mem_inter.mpr ⟨xe,?_⟩⟩
    by_cases xw : x ∈ W
    · exact mem_union_right _ (mem_inter.mpr
        ⟨all (mem_inter.mpr ⟨mem_verts_of_mem (mem_sdiff.mpr ⟨he,ec⟩) xe,xw⟩),xw⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨xv,xw⟩)
  exact ⟨tr,le_antisymm ((card_union_le _ _).trans (by
    rw [cu,← cv,card_sdiff_add_card_inter,minV.2])) (tau_le_card tr)⟩

end Simple
end JSP621.Score
