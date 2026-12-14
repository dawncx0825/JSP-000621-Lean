module
public import JSP621.MarkForm
public import JSP621.BundleLeaf
public import JSP621.RawPiece

/-! A leaf cannot lie on any packed base when the ordinary gap is
nonnegative. Besides the seven interior points, the leaf is lost,
and costs at least five more units in the deletion estimate. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K M : System α} {P : Finset (Occ α)}
  {a : Occ α} {F : Finset α} {t : α}

theorem Step.leaf_base (h : Step H H P) (nonneg : 0 ≤ gap H P)
    (ht : t ∈ F) (dt : deg H t = 1) (ha : a ∈ P) : F ∉ a.1 := by
  intro fa
  have v := h.hp.1.1 _ ha
  have fh := v.1 fa
  have no : t ∉ a.2 := fun m => by have := v.degree m; omega
  have sub : ({a} : Finset (Occ α)) ⊆ P := singleton_subset_iff.mpr ha
  have drop := h.bundle_drop sub nonneg (by simp)
  simp only [singleton_biUnion,card_singleton,mul_one] at drop
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H a.2)).edges_nonempty
  have bound := h.bundle_estimate sub (lt_of_le_of_lt hk (del_ssubset v.support v.nonempty)) ck
    (by rw [singleton_biUnion];exact (disjoint_verts_del H a.2).symm.mono_right (verts_mono hk))
  simp only [singleton_biUnion,card_singleton] at bound
  have gone : t ∉ verts K := by
    intro tv
    obtain ⟨e,he,te⟩ := in_verts_iff.mp tv
    obtain ⟨eh,ds⟩ := mem_filter.mp (hk he)
    have ef := card_le_one.mp (show (H.filter (t ∈ ·)).card ≤ 1 from dt.le)
      _ (mem_filter.mpr ⟨eh,te⟩) _ (mem_filter.mpr ⟨fh,ht⟩)
    have two := v.two_inside fa
    rw [ef] at ds
    rw [disjoint_iff_inter_eq_empty.mp ds,card_empty] at two
    omega
  have tm : t ∈ (verts H \ verts K) \ a.2 :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_verts_of_mem fh ht,gone⟩,no⟩
  have := card_pos.mpr ⟨_,tm⟩
  have := single_le_sum (f := deg H) (fun _ _ => Nat.zero_le _) tm
  omega

theorem FirstQ.leaf_max (h : FirstQ M) (cl : ClassQ K) (sm : size K < size M)
    (cr : Critical K) (co : Connected K) (hf : F ∈ K) (ht : t ∈ F) (dt : deg K t = 1) :
    ∃ P, Maximizing K K P ∧ gap K P ≤ 2 ∧
      (gap K P = 2 → ∀ a ∈ P, score K a.1 a.2 = 2) ∧
      (0 ≤ gap K P → ∀ a ∈ P, F ∉ a.1) := by
  obtain ⟨P,hp⟩ := exists_maximizing K K
  have st : Step K K P := ⟨cl.1,co,cr,fun _ hs => h.smaller K cl sm _ hs.1,hp⟩
  obtain ⟨ub,tie⟩ := h.smaller K cl sm K (Subset.refl _) cr co P hp
  refine ⟨P,hp,?_,tie,fun nn _ ha => st.leaf_base nn ht dt ha⟩
  rcases ub with lo|⟨_,_,alt⟩
  · exact lo
  apply (leaf_not_compatible hf ht (cl.1.1.card3 _ hf) ?_ alt).elim
  exact fun e he te => card_le_one.mp (show (K.filter (t ∈ ·)).card ≤ 1 from dt.le)
    _ (mem_filter.mpr ⟨he,te⟩) _ (mem_filter.mpr ⟨hf,ht⟩)
end JSP621.Score
