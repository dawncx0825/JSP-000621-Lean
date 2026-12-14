module
public import JSP621.ScoreTransfer

/-!
A local variant of Liu's Lemma 5. We reserve up to one unused position
outside all selected interiors. Only the upper bound, rigidity of selected
blocks at excess two and intact-pair prescriptions are needed.
-/
@[expose] public section

namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C O : System α}

/-- Numerical and rigidity assertions for the maximizing scored packings
of a piece. The ordinary edge labels O are fixed under restriction. -/
def Core (w : Finset α → ℕ) (O C : System α) : Prop :=
  ∀ P, Maximizing O C P →
    (excess (value w C) (amount C P) ≤ 2 ∨
      (value w C = 2 ∧ amount C P = 0 ∧ Compatible C)) ∧
    (excess (value w C) (amount C P) = 2 → ∀ a ∈ P, score C a.1 a.2 = 2)

/-- The weak slot bound. In the exceptional pair-compatible case only
strict matching is needed. In the ordinary case the fallback to two
slots is used solely at excess two. -/
theorem weak_piece (w : Finset α → ℕ) (hc : Connected H)
    (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H) (hs : C ⊂ H)
    (hn : C.Nonempty) (hcc : Critical C) (hcore : Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O C P)
    (hi : Nonnegative w O C → IntactPairs C P Prod.fst Prod.snd)
    {b : ℕ} (hb : b ≤ 1)
    (hfree : b = 1 → ∃ p ∈ incidences H C, ∀ a ∈ P, p.2 ∉ a.2) :
    ∃ c : ℕ, Slots H C c ∧
      2 * value w C + b ≤ (amount H P : ℤ) + c + (incidences H C).card := by
  have hone := one hcc (fun e he => hne _ (hs.1 he)) H
  obtain ⟨hbound,hint⟩ := hcore P hp
  rcases hbound with hbound | ⟨hv,hzero,hcompat⟩
  · obtain ⟨D,hdis,hD⟩ := Packing.charges (F := Prod.fst) hs.1
      (fun a ha => (hp.1.1 _ ha).2.1) hp.1.2
    have hsub : P.biUnion D ⊆ incidences H C := by
      intro p h
      obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp h
      exact positions_subset _ ((hp.1.1 _ ha).support) ((hD _ ha).1 hp')
    have hmem : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ a.2 := by
      intro a ha p h
      exact (mem_inter.mp (mem_sigma.mp ((hD a ha).1 h)).2).2
    have he : amount H P + (P.biUnion D).card = amount C P := by
      unfold amount total
      rw [card_biUnion hdis, ← sum_add_distrib]
      exact sum_congr rfl fun a ha => (hD a ha).2
    have hsum := card_sdiff_add_card_eq_card hsub
    have hreserve : b ≤ (incidences H C \ P.biUnion D).card := by
      by_cases h : b = 1
      · obtain ⟨p,hm,hout⟩ := hfree h
        rw [h]
        apply one_le_card.mpr
        refine ⟨p,mem_sdiff.mpr ⟨hm,?_⟩⟩
        intro hp'
        obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp'
        exact hout _ ha (hmem _ ha _ hpa)
      omega
    unfold excess at hbound
    by_cases hlow : 2 * value w C + b ≤ (amount H P : ℤ) + 1 + (incidences H C).card
    · exact ⟨1,hone,by omega⟩
    have hex : excess (value w C) (amount C P) = 2 := by unfold excess; omega
    have hpair := hi ((nonnegative_iff hp).mpr (by omega))
    have h2 : Slots H C 2 := by
      apply two_of_almost (A := P.biUnion D) hone (by omega)
      intro p h y hy
      obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp h
      exact hpair a ha (hint hex a ha) _ (hmem a ha p hpa) _ hy
    exact ⟨2,h2,by omega⟩
  · have h2 := compatible_slots hone hcompat
    have := h2.strict hc hne crit hs hn
    exact ⟨2,h2,by omega⟩

end JSP621.Score
