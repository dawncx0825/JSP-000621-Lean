module
public import JSP621.ScoreIntact

/-!
A block occurrence stores just its base edges and interior. The label map
is a witness of validity, so equivalent labelings never duplicate a score.
The set O keeps track of which edges are ordinary under restriction.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H B O K : System α} {k : Fin 3} {g : ℕ → α}

abbrev Occ (α : Type*) := System α × Finset α

def Valid (O B : System α) (a : Occ α) : Prop :=
  a.1 ⊆ O ∧ a.1 ⊆ B ∧
    ∃ k : Fin 3, ∃ g : ℕ → α, Set.InjOn g ↑(ends ∪ interior) ∧
      a.1 = edges k g ∧ a.2 = inside g

theorem Valid.support {a : Occ α} (h : Valid O B a) : a.2 ⊆ verts B := by
  obtain ⟨-,hb,k,g,-,he,hi⟩ := h
  rw [he] at hb
  rw [hi]
  exact interior_support hb

theorem Valid.nonempty {a : Occ α} (h : Valid O B a) : a.2.Nonempty := by
  obtain ⟨-,-,k,g,-,-,hi⟩ := h
  rw [hi]
  exact ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩

theorem Valid.mono {a : Occ α} (h : Valid O B a) (hb : B ⊆ H) : Valid O H a :=
  ⟨h.1,h.2.1.trans hb,h.2.2⟩

def Family (O B : System α) (P : Finset (Occ α)) : Prop :=
  (∀ a ∈ P, Valid O B a) ∧ (P : Set (Occ α)).PairwiseDisjoint Prod.snd

def amount (B : System α) (P : Finset (Occ α)) : ℕ := total B P Prod.fst Prod.snd

/-- The numerical hypothesis e_H ≥ 0 without choosing a maximizer.
The score of every packing is at most twice the potential. -/
def Nonnegative (w : Finset α → ℕ) (O H : System α) : Prop :=
  ∀ P, Family O H P → (amount H P : ℤ) ≤ 2 * value w H

theorem join_families {Q : System α → Finset (Occ α)}
    (hk : K ⊆ H) (hq : ∀ C ∈ comps K, Family O C (Q C)) :
    Family O H ((comps K).biUnion Q) ∧
      amount H ((comps K).biUnion Q) = ∑ C ∈ comps K, amount H (Q C) := by
  have hd : ∀ C ∈ comps K, ∀ D ∈ comps K, C ≠ D →
      ∀ a ∈ Q C, ∀ b ∈ Q D, Disjoint a.2 b.2 := by
    intro C hc D hd hcd a ha b hb
    exact (disjoint_verts_of_comps hc hd hcd).mono
      ((hq C hc).1 a ha).support ((hq D hd).1 b hb).support
  have hs : (comps K : Set (System α)).PairwiseDisjoint Q := by
    intro C hc D hd' hcd
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨x,hx⟩ := ((hq C hc).1 a ha).nonempty
    exact disjoint_left.mp (hd _ hc _ hd' hcd _ ha _ ha') hx hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨C,hc,ha⟩ := mem_biUnion.mp ha
    exact ((hq _ hc).1 _ ha).mono ((isClosedIn_of_mem_comps hc).1.trans hk)
  · intro a ha b hb hab
    obtain ⟨C,hc,ha⟩ := mem_biUnion.mp ha
    obtain ⟨D,hd',hb⟩ := mem_biUnion.mp hb
    by_cases he : C = D
    · subst D
      exact (hq _ hc).2 ha hb hab
    exact hd _ hc _ hd' he _ ha _ hb
  · unfold amount total
    exact sum_biUnion hs

/-- Transfer every component packing and insert the missing intact block
without overlap. Recompute scores in H rather than inheriting them from K. -/
theorem transfer {Q : System α → Finset (Occ α)}
    {w : Finset α → ℕ} (hpos : Nonnegative w O H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card = 0)
    (hk : K ⊆ del H (inside g)) (hq : ∀ C ∈ comps K, Family O C (Q C)) :
    (∑ C ∈ comps K, (amount H (Q C) : ℤ)) + 2 ≤ 2 * value w H := by
  obtain ⟨hf,hsum⟩ := join_families (hk.trans (del_subset _ _)) hq
  let a : Occ α := (edges k g, inside g)
  have hv : Valid O H a := ⟨ho,hb,k,g,hg,rfl,rfl⟩
  have hd : ∀ b ∈ (comps K).biUnion Q, Disjoint a.2 b.2 := by
    intro b h
    obtain ⟨C,hc,hm⟩ := mem_biUnion.mp h
    have hsub := (isClosedIn_of_mem_comps hc).1.trans hk
    exact (disjoint_verts_del H (inside g)).symm.mono_right
      (((hq _ hc).1 _ hm).support.trans (verts_mono hsub))
  have ha : a ∉ (comps K).biUnion Q := by
    intro hm
    obtain ⟨x,hx⟩ := hv.nonempty
    exact disjoint_left.mp (hd a hm) hx hx
  have hbig : Family O H (insert a ((comps K).biUnion Q)) := by
    constructor
    · intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact hv
      exact hf.1 _ h
    intro b hb c hc hne
    rcases mem_insert.mp hb with rfl | h
    · rcases mem_insert.mp hc with rfl | h'
      · exact (hne rfl).elim
      exact hd c h'
    rcases mem_insert.mp hc with rfl | h'
    · exact (hd b h).symm
    exact hf.2 h h' hne
  have hscore : score H a.1 a.2 = 2 := by
    change 2 - (contacts H k g).card = 2
    omega
  have he : amount H (insert a ((comps K).biUnion Q)) =
      2 + amount H ((comps K).biUnion Q) := by
    unfold amount total
    rw [sum_insert ha,hscore]
  have := hpos _ hbig
  rw [he,hsum] at this
  rw [← Nat.cast_sum]
  omega

end JSP621.Score

namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O K : System α} {k : Fin 3} {g : ℕ → α}

/-- Liu Proposition 4(1), intact-block step of the induction. The only
induction hypotheses are explicit assertions about connected critical
proper edge subfamilies. Their selected family can be any scored packing
for which the indicated clauses hold. No assumptions on replacement
systems, slots, exterior availability or numerical deletion inequalities
are used. -/
theorem intact_pair_of_smaller (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → ∃ P, Family O C P ∧
      (excess (value w C) (amount C P) ≤ 2 ∨
        (value w C = 2 ∧ amount C P = 0 ∧ Compatible C)) ∧
      (0 ≤ excess (value w C) (amount C P) →
        IntactPairs C P Prod.fst Prod.snd ∧ DefectivePairs C P Prod.fst Prod.snd) ∧
      (1 ≤ excess (value w C) (amount C P) →
        ThreeBlocks C P Prod.snd ∧ TwoOne C P Prod.fst Prod.snd) ∧
      (excess (value w C) (amount C P) = 2 → ∀ a ∈ P, score C a.1 a.2 = 2))
    {x y : α} (hx : x ∈ inside g) (hy : y ∈ verts H) :
    CanPrescribe H {x,y} := by
  refine intact_pair hne crit hg hb h0 (exterior_available w hw hc hne crit h3 hg hb h0 ?_) hx hy
  intro K hk hcrit _
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne _ (hsub.1 he)
  have hparts : ∀ C ∈ comps K, ∃ P, Family O C P ∧ ∃ c : ℕ, Slots H C c ∧
      2 * value w C + 1 ≤ (amount H P : ℤ) + c + (incidences H C).card := by
    intro C hC
    have hs : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hkn hC
    obtain ⟨P,hf,hbound,hpair,htri,hall⟩ := ih C hs hcc (component_connected hkn hC)
    refine ⟨P,hf,?_⟩
    exact piece_slots (F := Prod.fst) (I := Prod.snd) w hc hne crit hs
      (nonempty_of_mem_comps hC) hcc (fun a ha => (hf.1 a ha).2.1)
      (fun a ha => (hf.1 a ha).support) hf.2 hbound hpair htri hall
  choose! Q hQ using hparts
  exact ⟨fun C => amount H (Q C),
    transfer (Q := Q) hpos hg ho hb h0 hk (fun _ hC => (hQ _ hC).1),
    fun _ hC => (hQ _ hC).2⟩

end JSP621.Score

namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O : System α}

/-- A maximizing disjoint packing with all zero-score terms removed. -/
def Maximizing (O H : System α) (P : Finset (Occ α)) : Prop :=
  Family O H P ∧ (∀ a ∈ P, 0 < score H a.1 a.2) ∧
    ∀ Q, Family O H Q → amount H Q ≤ amount H P

theorem exists_maximizing (O H : System α) : ∃ P, Maximizing O H P := by
  classical
  let U := H.powerset ×ˢ (verts H).powerset
  let D := U.powerset.filter (Family O H)
  have hmem : ∀ Q, Q ∈ D ↔ Family O H Q := by
    intro Q
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
    intro a ha
    exact mem_product.mpr ⟨mem_powerset.mpr (h.1 _ ha).2.1,mem_powerset.mpr (h.1 _ ha).support⟩
  have hne : D.Nonempty := by
    refine ⟨∅,(hmem _).mpr ⟨by simp,?_⟩⟩
    intro a ha
    exact (notMem_empty a ha).elim
  obtain ⟨P,hP,hmax⟩ := exists_max_image D (amount H) hne
  let Q := P.filter (fun a => 0 < score H a.1 a.2)
  have hs : Q ⊆ P := filter_subset _ _
  have hf := (hmem _).mp hP
  have he : amount H Q = amount H P := by
    unfold amount total
    exact sum_subset hs fun a ha hq => Nat.eq_zero_of_not_pos
      (fun h => hq (mem_filter.mpr ⟨ha,h⟩))
  refine ⟨Q,⟨fun a ha => hf.1 a (hs ha),hf.2.subset (coe_subset.mpr hs)⟩,
    fun a ha => (mem_filter.mp ha).2,?_⟩
  intro X hx
  rw [he]
  exact hmax X ((hmem _).mpr hx)

theorem nonnegative_iff {w : Finset α → ℕ} {P : Finset (Occ α)}
    (hp : Maximizing O H P) :
    Nonnegative w O H ↔ 0 ≤ excess (value w H) (amount H P) := by
  unfold excess
  constructor
  · intro h
    have := h _ hp.1
    omega
  intro h Q hq
  have := hp.2.2 Q hq
  omega

/-- Intact-pair clause for an arbitrary disjoint family in H, assuming
only the stated parts of Proposition 4 on smaller critical pieces.
A maximizing packing in each such piece exists by finite maximization. -/
theorem intact_clause (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → ∀ P, Maximizing O C P →
      (excess (value w C) (amount C P) ≤ 2 ∨
        (value w C = 2 ∧ amount C P = 0 ∧ Compatible C)) ∧
      (0 ≤ excess (value w C) (amount C P) →
        IntactPairs C P Prod.fst Prod.snd ∧ DefectivePairs C P Prod.fst Prod.snd) ∧
      (1 ≤ excess (value w C) (amount C P) →
        ThreeBlocks C P Prod.snd ∧ TwoOne C P Prod.fst Prod.snd) ∧
      (excess (value w C) (amount C P) = 2 → ∀ a ∈ P, score C a.1 a.2 = 2))
    (P : Finset (Occ α)) (hp : Family O H P) : IntactPairs H P Prod.fst Prod.snd := by
  intro a ha hscore x hx y hy
  obtain ⟨ho,hb,k,g,hg,he,hi⟩ := hp.1 a ha
  rw [he] at ho hb
  rw [hi] at hx
  rw [he,hi] at hscore
  change 2 - (contacts H k g).card = 2 at hscore
  refine intact_pair_of_smaller w hw hc hne crit h3 hpos hg ho hb (by omega) ?_ hx hy
  intro C hs hcrit hc'
  obtain ⟨Q,hq⟩ := exists_maximizing O C
  exact ⟨Q,hq.1,ih C hs hcrit hc' Q hq⟩

end JSP621.Score
