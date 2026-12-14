module
public import JSP621.CrownTouch

/-! If the centered expansion supports an intact block on one arm,
its old part is trapped inside the block, by connectivity. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G O : System α} {a : Occ α}
local notation "M" => swap g G

theorem trapped (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hc : ∀ e ∈ M, e.card ≤ 3) (h : Valid (swap g O) M a)
    (touch : ¬ a.1 ⊆ O) (sa : score M a.1 a.2 = 2)
    (co : Connected M) (os : O ⊆ G) :
    G = O ∧ G ⊆ a.1 ∧ ∀ b, Valid (swap g O) M b → ¬ Disjoint a.2 b.2 := by
  have ordinary : ∀ e ∈ G, e ∈ a.1 → e ∈ O := by
    intro e eg ea
    rcases mem_union.mp (h.1 ea) with er|eo
    · obtain ⟨x,hx⟩ := touches er
      exact (disjoint_left.mp hd (mem_inter.mp hx).2
        (mem_verts_of_mem eg (mem_inter.mp hx).1)).elim
    exact eo
  have tg : ¬ a.1 ⊆ G := fun sub => touch (fun _ ea => ordinary _ (sub ea) ea)
  obtain ⟨ends,fill⟩ := intact hg hd hc h tg sa
  have front : verts (R g ∪ (G ∩ a.1)) ⊆ row g ∪ a.2 := by
    rw [verts_union,support]
    have t : T g ⊆ a.2 := by simpa only [T,image_insert,image_singleton] using fill
    refine union_subset (union_subset_union (Subset.refl _) t) ?_
    intro z hz
    by_cases za : z ∈ a.2
    · exact mem_union_right _ za
    have ze := mem_sdiff.mpr ⟨verts_mono inter_subset_right hz,za⟩
    rw [ends] at ze
    exact mem_union_left _ (by simp [row] at ze ⊢;tauto)
  have split : Disjoint (row g ∪ a.2) (verts (G \ a.1)) := by
    apply disjoint_union_left.mpr
    refine ⟨hd.mono_right (verts_mono sdiff_subset),disjoint_left.mpr ?_⟩
    intro x hx hv
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hv
    obtain ⟨eg,ne⟩ := mem_sdiff.mp he
    exact ne ((h.intact_iff sa (mem_union_right _ eg)).mpr (not_disjoint_iff.mpr ⟨x,xe,hx⟩))
  have all : G ⊆ a.1 := by
    by_contra no
    have dis : Disjoint (R g) G := by
      apply disjoint_left.mpr
      intro e er eg
      obtain ⟨x,hx⟩ := touches er
      exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_verts_of_mem eg (mem_inter.mp hx).1)
    have m := co.2 (R g ∪ (G ∩ a.1)) (G \ a.1)
      ⟨{g 2,g 0,g 1},mem_union_left _ (by simp [layout])⟩ (sdiff_nonempty.mpr no)
      (disjoint_union_left.mpr ⟨dis.mono_right sdiff_subset,
        disjoint_sdiff_self_right.mono_left inter_subset_right⟩)
      (by ext; simp [swap])
    rw [disjoint_iff_inter_eq_empty.mp (split.mono_left front),card_empty] at m
    omega
  refine ⟨Subset.antisymm (fun _ eg => ordinary _ eg (all eg)) os,all,?_⟩
  intro b hb dis
  have allVert : verts M ⊆ row g ∪ a.2 := by
    rw [inter_eq_left.mpr all] at front
    exact front
  have sub : b.2 ⊆ row g := fun x xb => (mem_union.mp
    (allVert (hb.support xb))).resolve_right (disjoint_right.mp dis xb)
  have := card_le_card sub
  rw [hb.seven,cardRow hg] at this
  omega

end JSP621.Crown
