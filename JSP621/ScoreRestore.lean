module
public import JSP621.ScoreSharp

/-!
Summing the Lemma 5 bound over actual residual components. Costs are
arbitrary edge weights ≥ 2, allowing marked triples, pairs and singletons.
The remaining vertices in this module are the support, so the disappearance
of isolates is charged directly in the vertex-count difference.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α}

noncomputable def value (w : Finset α → ℕ) (H : System α) : ℤ :=
  9 * (tau H : ℤ) - 2 * (verts H).card - ∑ e ∈ H, (w e : ℤ)

theorem value_sum (w : Finset α → ℕ) (hne : ∀ e ∈ K, e.Nonempty) :
    ∑ C ∈ comps K, value w C = value w K := by
  have hd : (comps K : Set (System α)).PairwiseDisjoint id :=
    fun _ ha _ hb hne' => disjoint_of_comps hne ha hb hne'
  have he := sum_biUnion (f := fun e => (w e : ℤ)) hd
  rw [biUnion_comps hne] at he
  unfold value
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum, ← tau_eq_sum_comps hne, sum_card_verts_comps hne]
  exact congrArg _ he.symm

theorem value_gain (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e) (hk : K ⊆ H)
    (hv : (verts K).card + 8 ≤ (verts H).card) (ht : tau H = tau K + 3) :
    4 * ((H \ K).card : ℤ) - 22 ≤ 2 * value w K - 2 * value w H := by
  have h : ∑ _e ∈ H \ K, (2 : ℤ) ≤ ∑ e ∈ H \ K, (w e : ℤ) :=
    sum_le_sum fun e he => by exact_mod_cast hw e (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at h
  have := sum_sdiff (f := fun e => (w e : ℤ)) hk
  unfold value
  omega

/-- Contacts counted separately on disjoint residual components cannot
double count an incidence of a removed edge. -/
theorem positions_bound (H K : System α) :
    (∑ C ∈ comps K, (incidences H C).card) ≤ (incidences H K).card := by
  have hs : ∀ C ∈ comps K, incidences H C ⊆ positions (H \ K) (verts C) :=
    fun _ hc => component_positions hc
  have hd : (comps K : Set (System α)).PairwiseDisjoint (incidences H) := by
    have hp := disjoint_positions (H \ K)
      (show (comps K : Set (System α)).PairwiseDisjoint verts from
        fun _ ha _ hb hne => disjoint_verts_of_comps ha hb hne)
    intro A ha B hb hne
    exact (hp ha hb hne).mono (hs _ ha) (hs _ hb)
  rw [← card_biUnion hd]
  apply card_le_card
  intro p hp
  obtain ⟨C,hc,hm⟩ := mem_biUnion.mp hp
  exact positions_subset _ (verts_mono (isClosedIn_of_mem_comps hc).1) (hs _ hc hm)

theorem links_bound (H K : System α) :
    ((comps K).biUnion (links H)).card ≤ (links H K).card := by
  apply card_le_card
  intro e he
  have hm := surviving_links H K he
  obtain ⟨C,hc,h⟩ := mem_biUnion.mp he
  obtain ⟨-,x,hx⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm,⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,
    verts_mono (isClosedIn_of_mem_comps hc).1 (mem_inter.mp hx).2⟩⟩⟩

/-- Lemma 5 in the exact arithmetic form needed below. -/
theorem piece_slots {β : Type*} {P : Finset β}
    {F : β → System α} {I : β → Finset α} (w : Finset α → ℕ)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hb : C ⊂ H) (hn : C.Nonempty) (hcrit : Critical C)
    (hf : ∀ a ∈ P, F a ⊆ C) (hv : ∀ a ∈ P, I a ⊆ verts C)
    (hd : (P : Set β).PairwiseDisjoint I)
    (hbound : excess (value w C) (total C P F I) ≤ 2 ∨
      (value w C = 2 ∧ total C P F I = 0 ∧ Compatible C))
    (hpairs : 0 ≤ excess (value w C) (total C P F I) →
      IntactPairs C P F I ∧ DefectivePairs C P F I)
    (htriples : 1 ≤ excess (value w C) (total C P F I) →
      ThreeBlocks C P I ∧ TwoOne C P F I)
    (hintact : excess (value w C) (total C P F I) = 2 →
      ∀ a ∈ P, score C (F a) (I a) = 2) :
    ∃ c : ℕ, Slots H C c ∧ 2 * value w C + 1 ≤
      (total H P F I : ℤ) + c + (incidences H C).card := by
  obtain ⟨c,-,-,hslots,hle⟩ := lemma5 hc hne crit hb hn hcrit hf hv hd
    (excess (value w C) (total C P F I))
    (hbound.imp_right (by rintro ⟨hv,hz,hc⟩; exact ⟨by simp [excess,hv,hz],hz,hc⟩))
    hpairs htriples hintact
  unfold excess at hle
  exact ⟨c,hslots,by omega⟩

/-- Summed deletion estimate retaining component and link counts. The
function r is the score in H of the packing retained from each component. -/
theorem aggregate (w : Finset α → ℕ)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hk : K ⊂ H) (r : System α → ℕ)
    (hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2 * value w C + 1 ≤ (r C : ℤ) + c + (incidences H C).card) :
    2 * value w K + (comps K).card ≤
      (∑ C ∈ comps K, (r C : ℤ)) + (links H K).card + (incidences H K).card := by
  choose! c h using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hc => (h C hc).2)
  have hkn : ∀ e ∈ K, e.Nonempty := fun _ he => hne _ (hk.1 he)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, value_sum w hkn,
    ← Nat.cast_sum] at hsum
  have hcap : (∑ C ∈ comps K, c C) ≤ (links H K).card := by
    rcases (comps K).eq_empty_or_nonempty with he | he
    · simp [he]
    exact (strict_matching hc hne crit _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 hk⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps ha hb hn)
      (fun _ hC => (h _ hC).1.capacity)).le.trans (links_bound H K)
  have := positions_bound H K
  rw [← Nat.cast_sum]
  omega

end JSP621.Score
