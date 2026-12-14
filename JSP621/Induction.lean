module

public import Formal757
public import JSP621.Potential
public import JSP621.TwoBlocks

/-!
Reductions for the ordinary triple systems of Liu, §2.3.
We use the edge-set representation of Ouahchi and Pan Arabica Systems.
Isolates are discarded, so an edgeless residual must be handled separately.
The partition argument adapts the proof strategy of PA757.good11_split.
-/

@[expose] public section

namespace JSP621
open E757 PA757
variable {α : Type*} [DecidableEq α] {H K A B : System α} {x : α}

/-- Liu's strong estimate on the support of a system. -/
def Strong9 (H : System α) : Prop :=
  H.Nonempty → 9 * tau H + 2 ≤ 4 * (verts H).card

/-- Minimality only among subfamilies of the original edges. -/
def FirstFailure (H : System α) : Prop :=
  ¬ Strong9 H ∧ ∀ K : System α, K ⊂ H → Strong9 K

theorem exists_firstFailure (h : ¬ Strong9 H) : ∃ K ⊆ H, FirstFailure K := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hall : ∀ K : System α, K ⊂ H → Strong9 K
    · exact ⟨H, Finset.Subset.refl _, h, hall⟩
    push Not at hall
    obtain ⟨K, hk, hk'⟩ := hall
    obtain ⟨J, hj, hj'⟩ := ih K hk hk'
    exact ⟨J, hj.trans hk.1, hj'⟩

theorem FirstFailure.nonempty (h : FirstFailure H) : H.Nonempty := by
  by_contra hn
  exact h.1 fun hh => (hn hh).elim

theorem FirstFailure.bad (h : FirstFailure H) : 4 * (verts H).card < 9 * tau H + 2 :=
  lt_of_not_ge (fun ht => h.1 fun _ => ht)

/-- A residual gets two units for *each* surviving component, including the
case of zero units for an empty residual. -/
theorem FirstFailure.residual (h : FirstFailure H) (ha : InA H) (hk : K ⊂ H) :
    9 * tau K + 2 * ncomp K ≤ 4 * (verts K).card := by
  have hne := (ha.mono hk.1).edges_nonempty
  have hs : ∑ C ∈ comps K, (9 * tau C + 2) ≤ ∑ C ∈ comps K, 4 * (verts C).card :=
    Finset.sum_le_sum fun C hc =>
      h.2 C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hk)
        (nonempty_of_mem_comps hc)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, ← tau_eq_sum_comps hne, sum_card_verts_comps hne,
    ← ncomp_eq_card_comps] at hs
  omega

/-- A missing vertex in all optimal covers of a nonempty branch supplies
four spare units. -/
theorem FirstFailure.unavailable (h : FirstFailure H) (ha : InA H)
    (hk : K ⊂ H) (hx : x ∈ verts K) (hu : ¬ Available K x) :
    9 * tau K + 2 + 4 ≤ 4 * (verts K).card := by
  have hn := (ha.mono hk.1).edges_nonempty
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hu ⟨T, hT, hm⟩)
  obtain ⟨e, he, -⟩ := in_verts_iff.mp hx
  have hpos := one_le_tau hn ⟨e, he⟩
  have hd : (del K {x}).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, tau_empty] at ht
    omega
  have hb := h.2 _ ((del_strict hx).trans hk) hd
  have hv := card_verts_del hx
  omega

theorem FirstFailure.cutFree (h : FirstFailure H) (ha : InA H) : CutFree H := by
  refine ⟨h.nonempty, ?_⟩
  intro A B hA hB hd he
  subst H
  have hsA : A ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := hB
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨e, Finset.mem_union_right _ he, fun h' => Finset.disjoint_left.mp hd h' he⟩
  have hsB : B ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := hA
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨e, Finset.mem_union_left _ he, Finset.disjoint_left.mp hd he⟩
  have hb := h.bad
  rw [verts_union] at hb
  have ht := tau_union_le (ha.mono hsA.1) (ha.mono hsB.1)
  have hv := Finset.card_union_add_card_inter (verts A) (verts B)
  have h1 := h.2 _ hsA hA
  have h2 := h.2 _ hsB hB
  have hi : 0 < (verts A ∩ verts B).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hi
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  by_cases ha' : Available A x
  · by_cases hb' : Available B x
    · have := tau_union_saving ha' hb'
      omega
    · have := h.unavailable ha hsB hxB hb'
      omega
  · have := h.unavailable ha hsA hxA ha'
    omega

/-- Equality of cover numbers is impossible on any proper subfamily. -/
theorem FirstFailure.strict_drop (h : FirstFailure H) (ha : InA H) (hk : K ⊂ H) :
    tau K < tau H := by
  rcases K.eq_empty_or_nonempty with he | he
  · rw [he, tau_empty]
    exact one_le_tau ha.edges_nonempty h.nonempty
  have ht := h.2 _ hk he
  have hv := Finset.card_le_card (verts_mono hk.1)
  have := h.bad
  omega

theorem FirstFailure.available (h : FirstFailure H) (ha : InA H) (hx : x ∈ verts H) :
    Available H x := by
  apply (available_iff ha).mpr
  have := h.strict_drop ha (del_strict hx)
  have := tau_le_tau_del_add_one ha.edges_nonempty x
  omega

theorem FirstFailure.critical (h : FirstFailure H) (ha : InA H)
    {f : Finset α} (hf : f ∈ H) : tau (H.erase f) + 1 = tau H := by
  obtain ⟨x, hx⟩ := ha.edges_nonempty _ hf
  have hs : del H {x} ⊆ H.erase f := by
    intro e he
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp he).1⟩
    rintro rfl
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hx (Finset.mem_singleton_self _)
  have hm := tau_mono (ha.mono (Finset.erase_subset f H)).edges_nonempty hs
  have hl := h.strict_drop ha (Finset.erase_ssubset hf)
  have hu := tau_le_tau_del_add_one ha.edges_nonempty x
  omega

/-- Any local restoration set of size k can lose fewer than 9k/4
support vertices, with a correction for the number of residual components. -/
theorem FirstFailure.restoration (h : FirstFailure H) (ha : InA H)
    (hk : K ⊂ H) {T : Finset α} (ht : IsTransversal (H \ K) T) :
    4 * (verts H \ verts K).card + 2 * ncomp K < 9 * T.card + 2 := by
  obtain ⟨U, hu, -⟩ := exists_tauSet (ha.mono hk.1).edges_nonempty
  have htr := transversal_union ht hu.1
  rw [Finset.sdiff_union_of_subset hk.1] at htr
  have h1 := tau_le_card htr
  have h2 := Finset.card_union_le T U
  have h3 := hu.2
  have h4 := h.residual ha hk
  have h5 := h.bad
  have hv := Finset.card_le_card (verts_mono hk.1)
  rw [Finset.card_sdiff_of_subset (verts_mono hk.1)]
  omega

/-- In particular, the seven interior points of a scored block cannot be
removed and restored by three points. This only needs a cover certificate,
not exact optimality on the block or connectedness of the remainder. -/
theorem FirstFailure.no_block (h : FirstFailure H) (ha : InA H)
    {I T : Finset α} (hi : I ⊆ verts H) (hi7 : I.card = 7)
    (hn : 8 ≤ (verts H).card) (ht : T.card ≤ 3)
    (hc : IsTransversal (H \ del H I) T) : False := by
  have hs := del_ssubset hi (Finset.card_pos.mp (by omega))
  have hr := h.restoration ha hs hc
  have hv := Finset.card_le_card (removed_subset hi)
  rcases (del H I).eq_empty_or_nonempty with he | he
  · rw [he] at hr
    simp only [verts, Finset.biUnion_empty, Finset.sdiff_empty] at hr
    unfold verts at hn
    omega
  · have := one_le_ncomp (ha.mono hs.1).edges_nonempty he
    omega

/-- The ordinary, no-score case of Proposition 4 would suffice after
the preceding local elimination. -/
theorem FirstFailure.positive (h : FirstFailure H) (ha : InA H) (hs : Sparse H) :
    3 ≤ potential (tau H) (verts H).card H.card 0 0 0 := by
  have hm := sparse_count ha hs h.nonempty
  have := h.bad
  unfold potential
  omega

section Sparse
variable [Infinite α]

theorem FirstFailure.density (h : FirstFailure H) (ha : InA H) (hs : Sparse H) :
    25 ≤ (verts H).card ∧ 17 * (verts H).card ≤ 18 * H.card + 11 := by
  have ht := sparse_inequality ha hs
  have hm := sparse_count ha hs h.nonempty
  have := h.bad
  omega

/-- A degree bound from I11 on the punctured system. Unlike the degree
bound from Liu §6, this does not depend on an auxiliary induction. -/
theorem FirstFailure.degree (h : FirstFailure H) (ha : InA H) (hs : Sparse H)
    (hx : x ∈ verts H) :
    2 * deg H x + 3 * (isolates H {x}).card + 11 * tau H ≤
      3 * (verts H).card + 2 * H.card + 8 := by
  have hdel := del_subset H {x}
  have ht := sparse_inequality (ha.mono hdel) (sparse_subset hs hdel)
  have hu := (available_iff ha).mp (h.available ha hx)
  have hv := card_verts_eq_del (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.card_singleton] at hv
  have hm := card_eq_card_del_add_deg H x
  omega

theorem FirstFailure.degree_bound (h : FirstFailure H) (ha : InA H) (hs : Sparse H)
    (hx : x ∈ verts H) :
    18 * deg H x + 27 * (isolates H {x}).card ≤ (verts H).card + 47 := by
  have hd := h.degree ha hs hx
  have hm := sparse_count ha hs h.nonempty
  have := h.bad
  omega

end Sparse
end JSP621

namespace JSP621
open E757 PA757

namespace Block
variable {α : Type*} [DecidableEq α] {H : System α}

/-- "At most one extra incidence" can be relaxed to every nonbase edge
touching the interior passing through a common interior point. -/
def Exposed (H : System α) (k : Fin 3) (g : ℕ → α) : Prop :=
  ∃ x ∈ inside g, ∀ e ∈ H, e ∉ edges k g → ¬ Disjoint e (inside g) → x ∈ e

theorem cover_exposed {k : Fin 3} {g : ℕ → α} (h : Exposed H k g) :
    ∃ T : Finset α, T.card ≤ 3 ∧ T ⊆ inside g ∧
      IsTransversal (H \ del H (inside g)) T := by
  obtain ⟨x, hx, hcontact⟩ := h
  obtain ⟨T, hsub, ht, hm, hh⟩ := prescribe k g hx
  refine ⟨T, ht, hsub, ?_⟩
  intro e he
  obtain ⟨he, hd⟩ := Finset.mem_sdiff.mp he
  by_cases hb : e ∈ edges k g
  · exact hh e hb
  · have hc := hcontact e he hb (fun h' => hd (Finset.mem_filter.mpr ⟨he, h'⟩))
    exact ⟨x, Finset.mem_inter.mpr ⟨hc, hm⟩⟩

/-- Count external incidences as ordered edge/point pairs. Separate
nonbase edges through the same point are counted separately. -/
def contacts (H : System α) (k : Fin 3) (g : ℕ → α) :=
  (H \ edges k g).sigma (fun e => e ∩ inside g)

theorem exposed_of_scored {k : Fin 3} {g : ℕ → α}
    (hl : (contacts H k g).card ≤ 1) : Exposed H k g := by
  rcases (contacts H k g).eq_empty_or_nonempty with he | he
  · refine ⟨g 3, Finset.mem_image_of_mem _ (show 3 ∈ interior by decide), ?_⟩
    intro e heH hb hd
    obtain ⟨x, hxe, hxi⟩ := Finset.not_disjoint_iff.mp hd
    have hmem : (⟨e,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
      Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨heH,hb⟩, Finset.mem_inter.mpr ⟨hxe,hxi⟩⟩
    rw [he] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨⟨f,x⟩, hfx⟩ := he
  refine ⟨x, (Finset.mem_inter.mp (Finset.mem_sigma.mp hfx).2).2, ?_⟩
  intro e heH hb hd
  obtain ⟨y, hye, hyi⟩ := Finset.not_disjoint_iff.mp hd
  have hy : (⟨e,y⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
    Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨heH,hb⟩, Finset.mem_inter.mpr ⟨hye,hyi⟩⟩
  have hxy : x = y := congrArg (fun z : Σ _ : Finset α, α => z.2)
    (Finset.card_le_one.mp hl _ hfx _ hy)
  exact hxy.symm ▸ hye

end Block

theorem FirstFailure.no_exposed {α : Type*} [DecidableEq α] [Infinite α]
    {H : System α} (h : FirstFailure H) (ha : InA H) (hs : Sparse H)
    {k : Fin 3} {g : ℕ → α} (hg : Set.InjOn g ↑Block.interior)
    (hb : Block.edges k g ⊆ H) : ¬ Block.Exposed H k g := by
  intro hex
  have hsub : Block.inside g ⊆ verts H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have him : i ∈ (Block.base k).biUnion id := by
      rw [(Block.incidence k).2.1]
      exact Finset.mem_union_right _ hi
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp him
    exact mem_verts_of_mem (hb (Finset.mem_image_of_mem _ he))
      (Finset.mem_image_of_mem _ hie)
  have hn : (Block.inside g).card = 7 := by
    unfold Block.inside
    rw [Finset.card_image_of_injOn hg]
    decide
  obtain ⟨T, ht, -, hT⟩ := Block.cover_exposed hex
  exact h.no_block ha hsub hn (le_trans (by decide : 8 ≤ 25) (h.density ha hs).1) ht hT

theorem FirstFailure.no_scored {α : Type*} [DecidableEq α] [Infinite α]
    {H : System α} (h : FirstFailure H) (ha : InA H) (hs : Sparse H)
    {k : Fin 3} {g : ℕ → α} (hg : Set.InjOn g ↑Block.interior)
    (hb : Block.edges k g ⊆ H) : 2 ≤ (Block.contacts H k g).card := by
  by_contra! hn
  exact h.no_exposed ha hs hg hb (Block.exposed_of_scored (by omega))

end JSP621

namespace JSP621.Packing
open E757 PA757 Finset
variable {α β : Type*} [DecidableEq α]
    {H B : System α} {P : Finset β} {F : β → System α} {I : β → Finset α}

/-- Incidences in the family D at points of a fixed interior. -/
def positions (D : System α) (V : Finset α) : Finset (Σ _ : Finset α, α) :=
  D.sigma fun e => e ∩ V

/-- The actual block score, with C denoting the six retained base edges. -/
def score (D C : System α) (V : Finset α) : ℕ :=
  2 - (positions (D \ C) V).card

theorem positions_add {C : System α} (hb : B ⊆ H) (hc : C ⊆ B) (V : Finset α) :
    (positions (H \ C) V).card =
      (positions (B \ C) V).card + (positions (H \ B) V).card := by
  have h : H \ C = (B \ C) ∪ (H \ B) := by
    ext e
    simp only [mem_sdiff, mem_union]
    specialize @hb e
    specialize @hc e
    tauto
  have hd : Disjoint (B \ C) (H \ B) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 (mem_sdiff.mp he).1
  unfold positions
  rw [card_sigma, card_sigma, card_sigma, h, sum_union hd]

/-- Disjoint interiors force disjoint sets of incidences. -/
theorem disjoint_positions (D : System α) (hd : (P : Set β).PairwiseDisjoint I) :
    (P : Set β).PairwiseDisjoint (fun x => positions D (I x)) := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro p hp hp'
  exact disjoint_left.mp (hd hx hy hxy)
    (mem_inter.mp (mem_sigma.mp hp).2).2 (mem_inter.mp (mem_sigma.mp hp').2).2

theorem positions_subset (D : System α) {V : Finset α} (h : V ⊆ verts B) :
    positions D V ⊆ positions D (verts B) := by
  intro p hp
  obtain ⟨he, hv⟩ := mem_sigma.mp hp
  exact mem_sigma.mpr ⟨he, inter_subset_inter (Subset.refl _) h hv⟩

/-- Section 2.4. Select an actual distinct incidence for each lost unit.
The argument is independent of how the disjoint packing was obtained. -/
theorem charges (hb : B ⊆ H) (hf : ∀ x ∈ P, F x ⊆ B)
    (hd : (P : Set β).PairwiseDisjoint I) :
    ∃ D : β → Finset (Σ _ : Finset α, α),
      (P : Set β).PairwiseDisjoint D ∧
      ∀ x ∈ P, D x ⊆ positions (H \ B) (I x) ∧
        score H (F x) (I x) + (D x).card = score B (F x) (I x) := by
  have h : ∀ x ∈ P, ∃ S ⊆ positions (H \ B) (I x),
      score H (F x) (I x) + S.card = score B (F x) (I x) := by
    intro x hx
    unfold score
    rw [positions_add hb (hf x hx)]
    obtain ⟨S, hs, hs'⟩ := exists_subset_card_eq
      (min_le_right (2 - (positions (B \ F x) (I x)).card) (positions (H \ B) (I x)).card)
    exact ⟨S, hs, by omega⟩
  choose! D hD using h
  refine ⟨D, ?_, hD⟩
  intro x hx y hy hxy
  exact (disjoint_positions (H \ B) hd hx hy hxy).mono (hD x hx).1 (hD y hy).1

/-- Loss is bounded by the total number of restored contacts in B. -/
theorem score_loss (hb : B ⊆ H) (hf : ∀ x ∈ P, F x ⊆ B)
    (hd : (P : Set β).PairwiseDisjoint I) (hv : ∀ x ∈ P, I x ⊆ verts B) :
    (∑ x ∈ P, score B (F x) (I x)) ≤ (∑ x ∈ P, score H (F x) (I x)) +
      (positions (H \ B) (verts B)).card := by
  obtain ⟨D, hdis, hD⟩ := charges hb hf hd
  have he := sum_congr (s₁ := P) (s₂ := P) rfl (fun x hx => (hD x hx).2)
  have hsub : P.biUnion D ⊆ positions (H \ B) (verts B) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.mp hp
    exact positions_subset _ (hv x hx) ((hD x hx).1 hpx)
  rw [sum_add_distrib, ← card_biUnion hdis] at he
  rw [← he]
  exact Nat.add_le_add_left (card_le_card hsub) _

/-- The sharper contact estimate underlying (5.1). Every intact block
needs at least three additional incidences and a defective one needs two. -/
theorem contact_budget (hb : B ⊆ H) (hf : ∀ x ∈ P, F x ⊆ B)
    (hd : (P : Set β).PairwiseDisjoint I) (hv : ∀ x ∈ P, I x ⊆ verts B)
    (hthree : ∀ x ∈ P, 3 ≤ (positions (H \ F x) (I x)).card)
    (hscored : ∀ x ∈ P, 0 < score B (F x) (I x)) :
    (∑ x ∈ P, score B (F x) (I x)) + P.card ≤ (positions (H \ B) (verts B)).card := by
  have hs : ∑ x ∈ P, (score B (F x) (I x) + 1) ≤
      ∑ x ∈ P, (positions (H \ B) (I x)).card := by
    apply sum_le_sum
    intro x hx
    have hm := hthree x hx
    rw [positions_add hb (hf x hx)] at hm
    have hh := hscored x hx
    unfold score at hh ⊢
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← card_biUnion (disjoint_positions (H \ B) hd)] at hs
  refine hs.trans (card_le_card ?_)
  intro p hp
  obtain ⟨x, hx, hpx⟩ := mem_biUnion.mp hp
  exact positions_subset _ (hv x hx) hpx

end JSP621.Packing

namespace JSP621
open E757 PA757

/-- Liu §2.3, the implication needed from Proposition 4. No assertion that
the potential hypothesis is proved. In an application to AP systems, Q-freeness
passes to K by taking a subfamily of H. -/
theorem strong9_of_pieces {α : Type*} [DecidableEq α] [Infinite α]
    {H : System α} (ha : InA H) (hs : Sparse H)
    (hpieces : ∀ K ⊆ H, CutFree K →
      (∀ e ∈ K, tau (K.erase e) + 1 = tau K) →
      (∀ k : Fin 3, ∀ g : ℕ → α, Set.InjOn g ↑(Block.ends ∪ Block.interior) →
        Block.edges k g ⊆ K → 2 ≤ (Block.contacts K k g).card) →
      potential (tau K) (verts K).card K.card 0 0 0 ≤ 2) :
    Strong9 H := by
  by_contra h
  obtain ⟨K, hk, hf⟩ := exists_firstFailure h
  have ha' := ha.mono hk
  have hs' := sparse_subset hs hk
  have hup := hpieces K hk (hf.cutFree ha') (fun _ he => hf.critical ha' he)
    (fun k g hg hb => hf.no_scored ha' hs'
      (hg.mono (Finset.coe_subset.mpr Finset.subset_union_right)) hb)
  have hlo := hf.positive ha' hs'
  omega

end JSP621
