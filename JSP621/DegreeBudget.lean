module
public import JSP621.WeakReduction

/-! Deletion with all lost degrees charged. The statement permits a
nonempty scored packing in the original system. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K O : System α}

theorem incidence_degree (D : System α) (V : Finset α) :
    (positions D V).card = ∑ x ∈ V, deg D x := by
  unfold deg positions
  rw [card_sigma]
  simp only [card_filter]
  rw [sum_comm (s := V)]
  apply sum_congr rfl
  intro e _
  rw [← card_filter]
  congr 1
  ext x
  simp [and_comm]

theorem lost_budget (ha : InA H) (sub : K ⊆ H) :
    (incidences H K).card + (∑ x ∈ verts H \ verts K, deg H x) =
      3 * (H \ K).card := by
  have h : ∀ x ∈ verts H \ verts K, deg H x = deg (H \ K) x := by
    intro x hx
    unfold deg
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun hk =>
        (mem_sdiff.mp hx).2 (mem_verts_of_mem hk hxe)⟩,hxe⟩
    intro he
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  unfold incidences
  rw [incidence_degree, sum_congr rfl h, add_comm, sum_sdiff (verts_mono sub),
    sum_deg_over (verts_mono (show H \ K ⊆ H from sdiff_subset)), ← sum_deg_card]
  exact sum_deg_eq (ha.mono sdiff_subset).1

/-- In a critical system satisfying the numerical induction hypothesis,
every deletion pays for the points lost and their full degrees. The
reserve b may be chosen separately in each surviving component. -/
theorem degree_budget (ha : InA H) (co : Connected H) (cr : Critical H)
    (ih : ∀ D ⊂ H, Critical D → Connected D → Core unitCost O D)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (sub : K ⊂ H) (ck : Critical K)
    (b : System α → ℕ) (hb : ∀ C ∈ comps K, b C ≤ 1)
    (hb' : ∀ C ∈ comps K, b C = 1 → Free H C) :
    excess (value unitCost H) (amount H P) +
      4 * ((verts H \ verts K).card : ℤ) +
      (∑ x ∈ verts H \ verts K, deg H x : ℕ) + (∑ C ∈ comps K, b C : ℕ) <
      18 * ((tau H : ℤ) - tau K) := by
  have hkn := (ha.mono sub.1).edges_nonempty
  have hloc : ∀ C ∈ comps K, ∃ Q, Family O C Q ∧
      ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C + b C ≤
        (amount H Q : ℤ) + c + (incidences H C).card := by
    intro C hc
    have s : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 sub
    have a := ha.mono s.1
    have r := ck.component hkn hc
    have d := component_connected hkn hc
    obtain ⟨Q,hq⟩ := exists_maximizing O C
    refine ⟨Q,hq.1,weak_piece unitCost co ha.edges_nonempty cr s d.1 r
      (ih C s r d) hq (fun pos => weak_intact unitCost (fun _ _ => le_rfl)
        d a.edges_nonempty r (fun e he => (a.1.card3 e he).le) pos
        (fun B hs => ih B (lt_trans hs s)) Q hq.1) (hb C hc) ?_⟩
    intro eq
    obtain ⟨p,hm,free⟩ := hb' C hc eq
    exact ⟨p,hm,fun a h => free a ⟨(hq.1.1 a h).2.1.trans s.1,(hq.1.1 a h).2⟩⟩
  choose! Q hQ using hloc
  choose! c h using fun C hC => (hQ C hC).2
  have hsum := sum_le_sum (s := comps K) (fun C hc => (h C hc).2)
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost hkn, ← Nat.cast_sum] at hsum
  have hcap : (∑ C ∈ comps K, c C) < (H \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr sub.2)
    exact (strict_matching co ha.edges_nonempty cr _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 sub⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun _ hC => (h _ hC).1.capacity)).trans_le (card_le_card (surviving_links H K))
  obtain ⟨hf,he⟩ := join_families (Q := Q) sub.1 (fun _ hc => (hQ _ hc).1)
  have hmax := hp.2.2 _ hf
  rw [he] at hmax
  have := lost_budget ha sub.1
  have := positions_bound H K
  have := card_sdiff_add_card_eq_card sub.1
  have := card_sdiff_add_card_eq_card (verts_mono sub.1)
  unfold excess
  rw [ordinary_value] at hsum ⊢
  omega

end JSP621.Score
