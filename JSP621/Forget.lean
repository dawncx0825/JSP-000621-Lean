module
public import JSP621.Twin
public import JSP621.WeakNumerics

/-!
Forgetting ordinary labels. Disjoint interiors imply disjoint bases,
so at most one occurrence of a packing can be lost per marked edge.
The increase by one in edge weight pays for both units of lost score.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H O : System α} {P Q : Finset (Occ α)}

theorem forget_amount (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hp : Family H H P) (hq : Maximizing O H Q) :
    amount H P ≤ amount H Q + 2 * (H \ O).card := by
  classical
  let R := P.filter (fun a => a.1 ⊆ O)
  have hr : R ⊆ P := filter_subset _ _
  have hR : Family O H R := by
    refine ⟨fun a ha => ⟨(mem_filter.mp ha).2,(hp.1 a (hr ha)).2⟩,?_⟩
    exact fun _ ha _ hb h => hp.2 (hr ha) (hr hb) h
  let D := fun a : Occ α => a.1 \ O
  have hsub : (P \ R).biUnion D ⊆ H \ O := by
    intro e he
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp he
    obtain ⟨he,hn⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨(hp.1 a (mem_sdiff.mp ha).1).2.1 he,hn⟩
  have hd : (↑(P \ R) : Set (Occ α)).PairwiseDisjoint D := by
    intro a ha b hb hne
    have h₁ : a ∈ P := (mem_sdiff.mp ha).1
    have h₂ : b ∈ P := (mem_sdiff.mp hb).1
    exact ((hp.1 a h₁).disjoint_base (hp.1 b h₂) (hp.2 h₁ h₂ hne) h3).mono
      sdiff_subset sdiff_subset
  have hu := card_le_card hsub
  rw [card_biUnion hd] at hu
  have hl : amount H (P \ R) ≤ ∑ a ∈ P \ R, 2 * (D a).card := by
    unfold amount total
    apply sum_le_sum
    intro a ha
    have hpos : 1 ≤ (D a).card := by
      apply card_pos.mpr
      apply sdiff_nonempty.mpr
      intro hm
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hm⟩)
    have hle : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
    omega
  rw [← mul_sum] at hl
  have he : amount H (P \ R) + amount H R = amount H P := by
    unfold amount total
    exact sum_sdiff hr
  have := hq.2.2 _ hR
  omega

theorem forget_value (w : Finset α → ℕ) (hw : ∀ e ∈ H, (if e ∈ O then 2 else 3) ≤ w e) :
    value w H + (H \ O).card ≤ value unitCost H := by
  have h : ∑ e ∈ H, ((2 : ℤ) + if e ∈ H \ O then 1 else 0) ≤ ∑ e ∈ H, (w e : ℤ) := by
    apply sum_le_sum
    intro e he
    have hw' := hw e he
    by_cases hm : e ∈ O <;> simp [he,hm] at hw' ⊢ <;> omega
  have he : H.filter (fun e => e ∈ H \ O) = H \ O :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr sdiff_subset)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,he,sum_const,nsmul_eq_mul] at h
  rw [ordinary_value]
  unfold value
  omega

theorem forget_excess (w : Finset α → ℕ) (hw : ∀ e ∈ H, (if e ∈ O then 2 else 3) ≤ w e)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hp : Family H H P) (hq : Maximizing O H Q) :
    excess (value w H) (amount H Q) ≤ excess (value unitCost H) (amount H P) := by
  have := forget_amount h3 hp hq
  have := forget_value w hw
  unfold excess
  omega

theorem forget_bound (w : Finset α → ℕ) (hw : ∀ e ∈ H, (if e ∈ O then 2 else 3) ≤ w e)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hcore : Core unitCost H H) (hq : Maximizing O H Q) :
    excess (value w H) (amount H Q) ≤ 2 ∨
      (H ⊆ O ∧ value unitCost H = 2 ∧ amount H Q = 0 ∧ Compatible H) := by
  obtain ⟨P,hp⟩ := exists_maximizing H H
  rcases (hcore P hp).1 with h | ⟨hv,hz,hcomp⟩
  · exact Or.inl ((forget_excess w hw h3 hp.1 hq).trans h)
  have hq' : Family H H Q :=
    ⟨fun a ha => ⟨(hq.1.1 _ ha).2.1,(hq.1.1 _ ha).2⟩,hq.1.2⟩
  have := hp.2.2 _ hq'
  by_cases h : H ⊆ O
  · exact Or.inr ⟨h,hv,by omega,hcomp⟩
  have := card_pos.mpr (sdiff_nonempty.mpr h)
  have := forget_value w hw
  left
  unfold excess
  omega

theorem forget_marks_two (w : Finset α → ℕ) (hw : ∀ e ∈ H, (if e ∈ O then 2 else 3) ≤ w e)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hcore : Core unitCost H H) (hm : ¬ H ⊆ O)
    (hq : Maximizing O H Q) :
    excess (value w H) (amount H Q) ≤ 2 :=
  (forget_bound w hw h3 hcore hq).resolve_right (fun h => hm h.1)

theorem forget_marks (w : Finset α → ℕ) (hw : ∀ e ∈ H, (if e ∈ O then 2 else 3) ≤ w e)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hcore : Core unitCost H H) :
    ∃ Q, Maximizing O H Q ∧ excess (value w H) (amount H Q) ≤ 4 := by
  obtain ⟨Q,hq⟩ := exists_maximizing O H
  refine ⟨Q,hq,?_⟩
  rcases forget_bound w hw h3 hcore hq with h|⟨_,hv,_,_⟩
  · omega
  have := forget_value w hw
  unfold excess
  omega

end JSP621.Score
