module
public import JSP621.WeakScore

/-! A deletion estimate for an ordinary least failure. We keep the
one unit saved by strict matching even when the residual is empty. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H C K : System α}

abbrev unitCost (_ : Finset α) : ℕ := 2

theorem ordinary_value (H : System α) :
    value unitCost H = 9 * (tau H : ℤ) - 2 * (verts H).card - 2 * H.card := by
  simp [value,unitCost,mul_comm]

theorem no_amount (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    {P : Finset (Occ α)} (h : Family H C P) :
    amount H P = 0 := by
  apply sum_eq_zero
  intro a ha'
  obtain ⟨ho,_,k,g,hg,he,hi⟩ := h.1 a ha'
  rw [he] at ho
  have hng := weak_no_block ha bad mini (hg.mono (by
    exact coe_subset.mpr subset_union_right)) ho
  have ht : 1 < (contacts H k g).card :=
    lt_of_not_ge (fun le => hng (exposed_of_scored le))
  change score H a.1 a.2 = 0
  rw [he,hi]
  change 2 - (contacts H k g).card = 0
  omega

def Free (H C : System α) : Prop :=
  ∃ p ∈ incidences H C, ∀ a, Valid H C a → p.2 ∉ a.2

def Paid (H C : System α) : Prop :=
  ∀ b : ℕ, b ≤ 1 → (b = 1 → Free H C) →
    ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C + b ≤
      (c : ℤ) + (incidences H C).card

theorem paid_sum (ha : InA H) (co : Connected H) (cr : Critical H)
    (sub : K ⊂ H) (paid : ∀ C ∈ comps K, Paid H C)
    (b : System α → ℕ) (hb : ∀ C ∈ comps K, b C ≤ 1)
    (hb' : ∀ C ∈ comps K, b C = 1 → Free H C) :
    2 * value unitCost K + (∑ C ∈ comps K, b C : ℕ) <
      ((H \ K).card : ℤ) + (∑ C ∈ comps K, (incidences H C).card : ℕ) := by
  have hloc := fun C hC => paid C hC (b C) (hb C hC) (hb' C hC)
  choose! c h using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hc => (h C hc).2)
  have hkn := (ha.mono sub.1).edges_nonempty
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost hkn, ← Nat.cast_sum] at hsum
  have hcap : (∑ C ∈ comps K, c C) < (H \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr sub.2)
    exact (strict_matching co ha.edges_nonempty cr _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 sub⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps ha hb hn)
      (fun _ hC => (h _ hC).1.capacity)).trans_le (card_le_card (surviving_links H K))
  omega

theorem deletion_tie (ha : InA H) (hs : Sparse H) (co : Connected H) (cr : Critical H)
    (bad : 4 * (verts H).card < 9 * tau H)
    {x : α} (hx : x ∈ verts H) (hd : 3 ≤ deg H x)
    (hk : K ⊆ del H {x}) (ht : tau K = tau (del H {x}))
    (paid : ∀ C ∈ comps K, Paid H C) :
    deg H x = 3 ∧ (∑ C ∈ comps K, (incidences H C).card) + deg H x =
      3 * (H \ K).card ∧ ∀ C ∈ comps K, ¬ Free H C := by
  classical
  have sub : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  let b : System α → ℕ := fun C => if Free H C then 1 else 0
  have h := paid_sum ha co cr sub paid b (by intro C _; unfold b; split <;> decide)
    (by intro C _; simp [b])
  rw [ordinary_value] at h
  have hu := sparse_count ha hs co.1
  have hv := card_le_card (verts_mono hk)
  have hv' := card_verts_del hx
  have he := card_sdiff_add_card_eq_card sub.1
  have ht' := tau_le_tau_del_add_one ha.edges_nonempty x
  have hp := positions_after_deletion ha hk
  have hi : (∑ C ∈ comps K, (incidences H C).card) ≤
      ∑ C ∈ comps K, (positions (H \ K) (verts C)).card :=
    sum_le_sum fun _ hc => card_le_card (component_positions hc)
  refine ⟨by omega,by omega,?_⟩
  intro C hc hf
  have hl : b C ≤ ∑ D ∈ comps K, b D :=
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hc
  have hb : b C = 1 := by simp [b,hf]
  omega

end JSP621.Score
