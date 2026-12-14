module
public import JSP621.DuoModel

/-! To project a saving transversal, keep the old terminals already
taken and use one if neither was taken. Taking both imposes an extra
unit on the old side, exactly paying for the second point. -/
@[expose] public section
namespace JSP621.Merge.Tab
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {t x y l : α} {e : Finset α}

theorem cover_cost (d : Tab H B C t x y l) {T : Finset α} (ht : IsTransversal C T) :
    ∃ W : Finset α, (T ∩ {x,y}) ⊆ W ∧ (({l,x,y} : Finset α) ∩ W).Nonempty ∧
      W.card + tau C ≤ (T ∩ verts C).card + 1 := by
  have valid : IsTransversal C (T ∩ verts C) := by
    intro r hr
    obtain ⟨z,hz⟩ := ht _ hr
    obtain ⟨zr,zt⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨zr,mem_inter.mpr ⟨zt,mem_verts_of_mem hr zr⟩⟩⟩
  have bound := tau_le_card valid
  rcases (T ∩ {x,y}).eq_empty_or_nonempty with none|some
  · exact ⟨{x},by simp [none],⟨x,by simp⟩,by rw [card_singleton];omega⟩
  refine ⟨T ∩ {x,y},Subset.refl _,?_,?_⟩
  · obtain ⟨z,hz⟩ := some
    exact ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).2,hz⟩⟩
  by_cases small : (T ∩ {x,y}).card ≤ 1
  · omega
  have same : T ∩ {x,y} = {x,y} :=
    eq_of_subset_of_card_le inter_subset_right (by rw [card_pair d.xy];omega)
  rw [same,card_pair d.xy]
  by_contra! large
  have sub : ({x,y} : Finset α) ⊆ T ∩ verts C := by
    have h : T ∩ {x,y} ⊆ T ∩ verts C := inter_subset_inter (Subset.refl _) (show ({x,y} : Finset α) ⊆ verts C from
      (subset_insert l _).trans d.old)
    rwa [same] at h
  exact d.incomp (x := x) (y := y) (by simp [d.terminals]) (by simp [d.terminals]) d.xy
    _ ⟨valid,by omega⟩ ⟨sub (by simp),sub (by simp)⟩

theorem erase_old (d : Tab H B C t x y l) (he : e ∈ H \ C) :
    tau ((model H C l x y).erase e) < tau (model H C l x y) := by
  obtain ⟨he,ec⟩ := mem_sdiff.mp he
  obtain ⟨T,ht,_⟩ := exists_tauSet (d.first.cl.1.mono (erase_subset e H)).edges_nonempty
  have ch : IsTransversal C T := fun _ hr =>
    ht.1 _ (mem_erase.mpr ⟨fun eq => ec (eq ▸ hr),comp_subset d.hc hr⟩)
  obtain ⟨W,sub,hit,bound⟩ := d.cover_cost ch
  have proj : IsTransversal ((model H C l x y).erase e) ((T \ verts C) ∪ W) := by
    intro f hf
    obtain ⟨ne,hf⟩ := mem_erase.mp hf
    rcases mem_insert.mp hf with eq|hf
    · rw [eq]
      obtain ⟨z,hz⟩ := hit
      exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_right _ (mem_inter.mp hz).2⟩⟩
    obtain ⟨z,hz⟩ := ht.1 _ (mem_erase.mpr ⟨ne,(mem_sdiff.mp hf).1⟩)
    obtain ⟨zf,zt⟩ := mem_inter.mp hz
    refine ⟨z,mem_inter.mpr ⟨zf,?_⟩⟩
    by_cases zc : z ∈ verts C
    · have zt' := mem_inter.mpr ⟨mem_verts_of_mem hf zf,zc⟩
      rw [inter_verts_sdiff_comp d.hc,d.terminals] at zt'
      exact mem_union_right _ (sub (mem_inter.mpr ⟨zt,zt'⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨zt,zc⟩)
  have := (tau_le_card proj).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter T (verts C)
  have := ht.2.trans_lt (d.first.cr e he)
  have := d.total
  rw [d.tau_model]
  omega

theorem critical (d : Tab H B C t x y l) : Critical (model H C l x y) := by
  intro f hf
  rcases mem_insert.mp hf with rfl|hf
  · rw [d.tau_model,model,erase_insert d.new]
    exact lt_of_le_of_lt d.outer_tau (by omega)
  exact d.erase_old hf

end JSP621.Merge.Tab
