module

public import JSP621.StrictHall

@[expose] public section

/-! The cover replacement step in Liu's strict matching lemma. This also
works in systems containing marked triples, pairs and singleton edges,
as neither uniformity nor sparsity is required. -/

open E757 PA757 Finset
namespace JSP621
variable {α : Type*} [DecidableEq α] {H : System α}

def links (H B : System α) : System α :=
  (H \ B).filter fun i => (i ∩ verts B).Nonempty

def HasCapacity (H B : System α) (c : ℕ) : Prop :=
  ∀ A ⊆ links H B, A.card ≤ c → ∃ U, IsTauSet B U ∧ IsTransversal A U

lemma link_exists (hc : Connected H) {B : System α} (hB : B.Nonempty) (hb : B ⊂ H) :
    (links H B).Nonempty := by
  have hn := sdiff_nonempty.mpr hb.2
  have h := hc.2 B (H \ B) hB hn disjoint_sdiff_self_right (union_sdiff_of_subset hb.1)
  obtain ⟨x, hx⟩ := card_pos.mp h
  obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxH
  exact ⟨i, mem_filter.mpr ⟨hi, ⟨x, mem_inter.mpr ⟨hxi, hxB⟩⟩⟩⟩

theorem strict_matching (hc : Connected H)
    (hne : ∀ i ∈ H, i.Nonempty) (crit : ∀ i ∈ H, tau (H.erase i) < tau H)
    (P : Finset (System α)) (c : System α → ℕ) (hp : P.Nonempty)
    (proper : ∀ B ∈ P, B.Nonempty ∧ B ⊂ H)
    (sep : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint (verts B) (verts C))
    (cap : ∀ B ∈ P, HasCapacity H B (c B)) :
    ∑ B ∈ P, c B < (P.biUnion (links H)).card := by
  apply strict_hall _ _ hp
  rintro X hs ⟨B,hB⟩ ⟨a, bound, cover⟩
  obtain ⟨i, hi⟩ := link_exists hc (proper B (hs hB)).1 (proper B (hs hB)).2
  obtain ⟨hiB, x, hx⟩ := mem_filter.mp hi
  have hiH := (mem_sdiff.mp hiB).1
  have hiC : ∀ C ∈ X, i ∉ C := by
    intro C hC hi'
    by_cases eq : B = C
    · subst C
      exact (mem_sdiff.mp hiB).2 hi'
    exact disjoint_left.mp (sep B (hs hB) C (hs hC) eq) (mem_inter.mp hx).2
      (mem_verts_of_mem hi' (mem_inter.mp hx).1)
  obtain ⟨T, ht, _⟩ := exists_tauSet (E := H.erase i)
    (fun e he => hne e (mem_erase.mp he).2)
  have can : ∀ C ∈ X, ∃ U, IsTauSet C U ∧ IsTransversal (a C) U :=
    fun C hC => cap C (hs hC) _ (bound C hC).1 (bound C hC).2
  choose! U hu using can
  let V := fun C => T ∩ verts C
  have localSize : ∀ C ∈ X, (U C).card ≤ (V C).card := by
    intro C hC
    rw [(hu C hC).1.2]
    apply tau_le_card
    intro e he
    have hne' : e ≠ i := fun h => hiC C hC (h ▸ he)
    obtain ⟨z, hz⟩ := ht.1 e (mem_erase.mpr ⟨hne', (proper C (hs hC)).2.1 he⟩)
    obtain ⟨he', hz'⟩ := mem_inter.mp hz
    exact ⟨z, mem_inter.mpr ⟨he', mem_inter.mpr ⟨hz', mem_verts_of_mem he he'⟩⟩⟩
  have dis : (X : Set (System α)).PairwiseDisjoint V := by
    intro C hC D hD hcd
    exact (sep C (hs hC) D (hs hD) hcd).mono inter_subset_right inter_subset_right
  have sz : (X.biUnion U).card ≤ (X.biUnion V).card := by
    rw [card_biUnion dis]
    exact card_biUnion_le.trans (sum_le_sum localSize)
  have sub : X.biUnion V ⊆ T := by
    intro z hz
    obtain ⟨C, _, h⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp h).1
  have tr : IsTransversal H ((T \ X.biUnion V) ∪ X.biUnion U) := by
    intro e he
    by_cases inPiece : ∃ C ∈ X, e ∈ C
    · obtain ⟨C,hC,heC⟩ := inPiece
      obtain ⟨z,hz⟩ := (hu C hC).1.1 e heC
      exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_union_right _
        (mem_biUnion.mpr ⟨C,hC,(mem_inter.mp hz).2⟩)⟩⟩
    by_cases touch : e ∈ X.biUnion (links H)
    · obtain ⟨C,hC,heC⟩ := cover e touch
      obtain ⟨z,hz⟩ := (hu C hC).2 e heC
      exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_union_right _
        (mem_biUnion.mpr ⟨C,hC,(mem_inter.mp hz).2⟩)⟩⟩
    have noti : e ≠ i := fun h => touch (h.symm ▸ mem_biUnion.mpr ⟨B,hB,hi⟩)
    obtain ⟨z,hz⟩ := ht.1 e (mem_erase.mpr ⟨noti,he⟩)
    obtain ⟨hze,hzt⟩ := mem_inter.mp hz
    refine ⟨z, mem_inter.mpr ⟨hze, mem_union_left _ (mem_sdiff.mpr ⟨hzt, ?_⟩)⟩⟩
    intro hzV
    obtain ⟨C,hC,hv⟩ := mem_biUnion.mp hzV
    exact touch (mem_biUnion.mpr ⟨C,hC, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨he, fun heC => inPiece ⟨C,hC,heC⟩⟩,
       ⟨z,mem_inter.mpr ⟨hze,(mem_inter.mp hv).2⟩⟩⟩⟩)
  have h1 := (tau_le_card tr).trans (card_union_le _ _)
  rw [card_sdiff_of_subset sub] at h1
  have h2 := crit i hiH
  have h3 := ht.2
  have h4 := card_le_card sub
  omega

end JSP621
