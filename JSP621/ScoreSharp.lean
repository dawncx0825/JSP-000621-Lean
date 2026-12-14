module
public import JSP621.ScoreCapacity
public import JSP621.Local

/-!
Liu §5.1. We use the actual incidence set inside the restored interiors,
so its complement consists of unprotected positions. At most one such
position suffices for two slots if the intact-pair assertion holds.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α β : Type*} [DecidableEq α] {H B : System α} {P : Finset β}
    {F : β → System α} {I : β → Finset α}

theorem total_le_twice (B : System α) (P : Finset β) (F : β → System α)
    (I : β → Finset α) : total B P F I ≤ 2 * P.card := by
  have h : ∑ a ∈ P, score B (F a) (I a) ≤ ∑ _a ∈ P, 2 :=
    sum_le_sum fun _ _ => Nat.sub_le _ _
  rw [sum_const, smul_eq_mul,mul_comm] at h
  exact h

/-- At least three incidences per intact block, all on protected positions. -/
theorem two_of_intact (hone : Slots H B 1)
    (hv : ∀ a ∈ P, I a ⊆ verts B) (hd : (P : Set β).PairwiseDisjoint I)
    (hthree : ∀ a ∈ P, 3 ≤ (positions (H \ B) (I a)).card)
    (hint : ∀ a ∈ P, score B (F a) (I a) = 2)
    (hpair : IntactPairs B P F I)
    (hi : (incidences H B).card ≤ 3 * P.card + 1) :
    Slots H B 2 := by
  let O : β → Finset (Position α) := fun a => positions (H \ B) (I a)
  have hs : P.biUnion O ⊆ incidences H B := by
    intro p hp
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    exact positions_subset _ (hv _ ha) hp
  have hl : 3 * P.card ≤ (P.biUnion O).card := by
    rw [card_biUnion (show (P : Set β).PairwiseDisjoint O from disjoint_positions _ hd)]
    have h : ∑ _a ∈ P, 3 ≤ ∑ a ∈ P, (O a).card := sum_le_sum hthree
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h
  apply two_of_almost (A := P.biUnion O) hone
  · have := card_sdiff_add_card_eq_card hs
    omega
  intro p hp y hy
  obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
  exact hpair _ ha (hint _ ha) _ (mem_inter.mp (mem_sigma.mp hp).2).2 _ hy

/-- The sharper estimate (5.1). The full three-point prescription theorem
is not needed here. At equality the two slots are real capacities, and
either the score is zero at P=2 or all the positions are accounted for
by intact interiors. -/
theorem sharper (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hb : B ⊂ H) (hn : B.Nonempty) (hcrit : Critical B)
    (hf : ∀ a ∈ P, F a ⊆ B) (hv : ∀ a ∈ P, I a ⊆ verts B)
    (hd : (P : Set β).PairwiseDisjoint I)
    (hscored : ∀ a ∈ P, 0 < score B (F a) (I a))
    (hthree : ∀ a ∈ P, 3 ≤ (positions (H \ F a) (I a)).card)
    (v : ℤ)
    (hbound : excess v (total B P F I) ≤ 2 ∨
      (v = 2 ∧ total B P F I = 0 ∧ Compatible B))
    (heq : excess v (total B P F I) = 2 →
      (∀ a ∈ P, score B (F a) (I a) = 2) ∧ IntactPairs B P F I) :
    ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ Slots H B c ∧
      6 * v ≤ 2 * ((incidences H B).card : ℤ) + 3 * c ∧
      (6 * v = 2 * ((incidences H B).card : ℤ) + 3 * c →
        c = 2 ∧ ((incidences H B).card : ℤ) = 3 * (v - 1) ∧
        ((v = 2 ∧ total B P F I = 0) ∨
          ((P.card : ℤ) = v - 1 ∧ ∀ a ∈ P, score B (F a) (I a) = 2))) := by
  have h1 := one hcrit (fun f h => hne f (hb.1 h)) H
  have hstrict := h1.strict hc hne crit hb hn
  have ht : total B P F I + P.card ≤ (incidences H B).card :=
    contact_budget hb.1 hf hd hv hthree hscored
  have hu := total_le_twice B P F I
  rcases hbound with hbnd|⟨rfl,hzero,hpair⟩
  · by_cases low : excess v (total B P F I) ≤ 1
    · unfold excess at low
      exact ⟨1,Or.inl rfl,h1,by omega,by omega⟩
    have he : excess v (total B P F I) = 2 := by omega
    obtain ⟨hA,hp⟩ := heq he
    have hl : total B P F I = 2 * P.card := by
      unfold total
      rw [sum_congr rfl hA, sum_const, smul_eq_mul, mul_comm]
    unfold excess at he
    by_cases hi : (incidences H B).card ≤ 3 * P.card + 1
    · have hi3 : ∀ a ∈ P, 3 ≤ (positions (H \ B) (I a)).card := by
        intro a ha
        have hs := hthree a ha
        rw [positions_add hb.1 (hf _ ha)] at hs
        have := hA a ha
        unfold score at this
        omega
      have h2 := two_of_intact h1 hv hd hi3 hA hp hi
      refine ⟨2,Or.inr rfl,h2,by omega,?_⟩
      intro _
      exact ⟨rfl,by omega, Or.inr ⟨by omega,hA⟩⟩
    exact ⟨1,Or.inl rfl,h1,by omega,by omega⟩
  · have h2 := compatible_slots h1 hpair
    have := h2.strict hc hne crit hb hn
    refine ⟨2,Or.inr rfl,h2,by omega,?_⟩
    intro _
    exact ⟨rfl,by omega,Or.inl ⟨rfl,hzero⟩⟩

theorem affordable_of_sharper
    {c : ℕ} (hc : Slots H B c)
    (h : 6 * potential (tau B) (verts B).card B.card 0 0 0 ≤
      2 * ((incidences H B).card : ℤ) + 3 * c) : Affordable H B := by
  refine ⟨c,hc.capacity,?_⟩
  unfold potential incidences at h
  omega

end JSP621.Score
