module

public import Mathlib

@[expose] public section

/-!
Finite-set exterior rank for the argument in §§12–15 of Peilin Liu,
*Five ninths for Sidon subsets of (4,5)-sets*, v1. The definition is equation (12.1).
The closure and counting arguments below avoid a generic-field representation.
-/

namespace JSP621.Exterior

open Finset

variable {α : Type*} [DecidableEq α]
abbrev Family (α : Type*) := Finset (Finset α)
def support (J : Family α) : Finset α := J.biUnion id
def weight (J : Family α) (X : Finset α) : ℤ :=
  ((support J ∪ X).card : ℤ) - J.card
def rank (B : Family α) (X : Finset α) : ℤ :=
  B.powerset.inf' ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (fun J => weight J X)

variable {B J K : Family α} {X Y : Finset α}

theorem rank_le (h : J ⊆ B) (X : Finset α) : rank B X ≤ weight J X :=
  inf'_le _ (mem_powerset.mpr h)

theorem rank_attained (B : Family α) (X : Finset α) :
    ∃ J ⊆ B, rank B X = weight J X := by
  obtain ⟨J,hJ,hv⟩ := exists_mem_eq_inf'
    (show B.powerset.Nonempty from ⟨∅, mem_powerset.mpr (empty_subset _)⟩)
    (fun J => weight J X)
  exact ⟨J, mem_powerset.mp hJ, hv⟩

theorem rank_card (B : Family α) (X : Finset α) : rank B X ≤ X.card := by
  simpa [weight,support] using rank_le (empty_subset B) X

theorem rank_mono (B : Family α) (h : X ⊆ Y) : rank B X ≤ rank B Y := by
  obtain ⟨J,hJ,hv⟩ := rank_attained B Y
  have hcard := card_le_card (union_subset_union (Subset.refl (support J)) h)
  have hu := rank_le hJ X
  unfold weight at hu hv
  omega

theorem rank_submod (B : Family α) (X Y : Finset α) :
    rank B (X ∪ Y) + rank B (X ∩ Y) ≤ rank B X + rank B Y := by
  obtain ⟨J,hJ,hx⟩ := rank_attained B X
  obtain ⟨K,hK,hy⟩ := rank_attained B Y
  have hu := rank_le (union_subset hJ hK) (X ∪ Y)
  have hi := rank_le (Subset.trans (inter_subset_left (s₂ := K)) hJ) (X ∩ Y)
  have hu' : support (J ∪ K) ∪ (X ∪ Y) = (support J ∪ X) ∪ (support K ∪ Y) := by
    unfold support
    rw [union_biUnion]
    ac_rfl
  have hi' : support (J ∩ K) ∪ (X ∩ Y) ⊆ (support J ∪ X) ∩ (support K ∪ Y) := by
    exact subset_inter
      (union_subset_union (biUnion_subset_biUnion_of_subset_left id inter_subset_left)
        inter_subset_left)
      (union_subset_union (biUnion_subset_biUnion_of_subset_left id inter_subset_right)
        inter_subset_right)
  have hh := card_le_card hi'
  have h1 := card_union_add_card_inter (support J ∪ X) (support K ∪ Y)
  have h2 := card_union_add_card_inter J K
  unfold weight at hx hy hu hi
  rw [hu'] at hu
  omega

/-- A largest minimizer gives a closed set. Every nonempty family of rows
outside that minimizer has strictly more external points than rows. -/
theorem closed_extension (B : Family α) (X : Finset α) :
    ∃ J ⊆ B, ∃ H : Finset α, X ⊆ H ∧ support J ⊆ H ∧ rank B H = rank B X ∧
      ∀ K ⊆ B, Disjoint J K → K.Nonempty → K.card < (support K \ H).card := by
  obtain ⟨I,hI,hi⟩ := rank_attained B X
  let opt := B.powerset.filter fun J => rank B X = weight J X
  have hi' : I ∈ opt := mem_filter.mpr ⟨mem_powerset.mpr hI,hi⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image opt card ⟨I,hi'⟩
  obtain ⟨hj,hmin⟩ := mem_filter.mp hJ
  have hjb := mem_powerset.mp hj
  let H := support J ∪ X
  have hx : X ⊆ H := subset_union_right
  have hjh : support J ⊆ H := subset_union_left
  refine ⟨J,hjb,H,hx,hjh,le_antisymm ?_ (rank_mono B hx),?_⟩
  · have hu := rank_le hjb H
    rw [hmin]
    unfold weight at hu ⊢
    rwa [union_eq_right.mpr hjh] at hu
  intro K hk hd hn
  have hsub := union_subset hjb hk
  have hlo := rank_le hsub X
  have hcard := card_union_of_disjoint hd
  have hlt : rank B X < weight (J ∪ K) X := by
    refine lt_of_le_of_ne hlo ?_
    intro he
    have ht := hmax (J ∪ K) (mem_filter.mpr ⟨mem_powerset.mpr hsub,he⟩)
    have hpos := card_pos.mpr hn
    omega
  have h0 : support (J ∪ K) ∪ X = support K ∪ H := by
    unfold H support
    rw [union_biUnion]
    ac_rfl
  have h1 := card_union_add_card_inter (support K) H
  have h2 := card_sdiff_add_card_inter (support K) H
  rw [hmin] at hlt
  unfold weight at hlt
  rw [h0] at hlt
  change (H.card : ℤ) - _ < _ at hlt
  omega

/-- Finite inequalities satisfied by either witness family in Liu (13.1).
`A` and `P` are the two terminal pairs. -/
structure Witness (W : Family α) (A P : Finset α) : Prop where
  terminals : P ⊆ support W \ A
  count : (support W \ A).card = W.card + 1
  strict : ∀ K ⊆ W, K.Nonempty → K.card < (support K \ A).card
  proper : ∀ K ⊆ W, K ≠ W → K.card + 2 ≤ ((support K \ A) ∪ P).card

variable {W W' : Family α} {A A' H P : Finset α}

theorem support_mono (h : J ⊆ K) : support J ⊆ support K :=
  biUnion_subset_biUnion_of_subset_left id h

theorem Witness.outside (hw : Witness W A P)
    (hb : W ⊆ B) (hj : support J ⊆ H)
    (hf : ∀ K ⊆ B, Disjoint J K → K.Nonempty → K.card < (support K \ H).card)
    (ha : A ⊆ H) (hp : ¬ P ⊆ H) :
    Disjoint J W ∧ support W \ H = support W \ A := by
  have hn : (W \ J).Nonempty := by
    by_contra hn
    apply hp
    have hsub : W ⊆ J := by
      intro e he
      by_contra he'
      exact hn ⟨e,mem_sdiff.mpr ⟨he,he'⟩⟩
    exact Subset.trans hw.terminals
      (Subset.trans sdiff_subset (Subset.trans (support_mono hsub) hj))
  have hd : Disjoint J (W \ J) := by
    exact Finset.disjoint_left.mpr fun _ h h2 => (mem_sdiff.mp h2).2 h
  have hlo := hf (W \ J) (Subset.trans sdiff_subset hb) hd hn
  have hdis : Disjoint J W := by
    rw [Finset.disjoint_left]
    intro e he he'
    have hhi := hw.strict (W ∩ J) inter_subset_left ⟨e,mem_inter.mpr ⟨he',he⟩⟩
    have hbound : (support (W \ J) \ H) ∪ (support (W ∩ J) \ A) ⊆ support W \ A := by
      apply union_subset
      · exact sdiff_subset_sdiff (support_mono sdiff_subset) ha
      · exact sdiff_subset_sdiff (support_mono inter_subset_left) (Subset.refl A)
    have hsep : Disjoint (support (W \ J) \ H) (support (W ∩ J) \ A) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (hj (support_mono inter_subset_right (mem_sdiff.mp hy).1))
    have hsum := card_le_card hbound
    rw [card_union_of_disjoint hsep,hw.count] at hsum
    have ht := card_sdiff_add_card_inter W J
    omega
  have hq : W \ J = W := sdiff_eq_self_of_disjoint hdis.symm
  rw [hq] at hlo
  refine ⟨hdis,eq_of_subset_of_card_le (sdiff_subset_sdiff (Subset.refl _) ha) ?_⟩
  rw [hw.count]
  omega

/-- Without choosing a field, two different witnesses on a common pair
force that pair into the closure of the two other terminal pairs. -/
theorem two_witness_rank (hw : Witness W A P) (hw' : Witness W' A' P)
    (hb : W ⊆ B) (hb' : W' ⊆ B) (hne : W ≠ W') (ha : A ⊆ X) (ha' : A' ⊆ X) :
    rank B (X ∪ P) = rank B X := by
  obtain ⟨J,_,H,hx,hj,hr,hf⟩ := closed_extension B X
  suffices P ⊆ H by
    exact le_antisymm ((rank_mono B (union_subset hx this)).trans_eq hr)
      (rank_mono B subset_union_left)
  by_contra hp
  have ⟨hd,he⟩ := hw.outside hb hj hf (Subset.trans ha hx) hp
  have ⟨hd',he'⟩ := hw'.outside hb' hj hf (Subset.trans ha' hx) hp
  have hi : (W ∩ W').card + 2 ≤ ((support (W ∩ W') \ H) ∪ P).card := by
    have hh : ∀ {T C}, Witness T C P → support T \ H = support T \ C →
        W ∩ W' ⊆ T → W ∩ W' ≠ T →
        (W ∩ W').card + 2 ≤ ((support (W ∩ W') \ H) ∪ P).card := by
      intro T C ht heq hs hn
      refine (ht.proper _ hs hn).trans (card_le_card (union_subset_union ?_ (Subset.refl P)))
      intro x hm
      have hm' : x ∈ support T \ C :=
        mem_sdiff.mpr ⟨support_mono hs (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
      rw [← heq] at hm'
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1,(mem_sdiff.mp hm').2⟩
    by_cases ht : W ∩ W' = W
    · exact hh hw' he' inter_subset_right (fun h => hne (ht.symm.trans h))
    · exact hh hw he inter_subset_left ht
  have hsub : (support (W ∩ W') \ H) ∪ P ⊆ (support W \ H) ∩ (support W' \ H) := by
    apply union_subset
    · exact subset_inter
        (sdiff_subset_sdiff (support_mono inter_subset_left) (Subset.refl H))
        (sdiff_subset_sdiff (support_mono inter_subset_right) (Subset.refl H))
    · rw [he,he']
      exact subset_inter hw.terminals hw'.terminals
  have ht := hi.trans (card_le_card hsub)
  have hn : (W ∪ W').Nonempty := by
    by_contra hn
    exact hne (by ext e; exact ⟨fun h => False.elim (hn ⟨e,mem_union_left _ h⟩),
      fun h => False.elim (hn ⟨e,mem_union_right _ h⟩)⟩)
  have hu := hf (W ∪ W') (union_subset hb hb') (disjoint_union_right.mpr ⟨hd,hd'⟩) hn
  have eq : support (W ∪ W') \ H = (support W \ H) ∪ (support W' \ H) := by
    unfold support
    rw [union_biUnion]
    ext
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq] at hu
  have h1 := card_union_add_card_inter (support W \ H) (support W' \ H)
  have h2 := card_union_add_card_inter W W'
  rw [he,he'] at h1 ht hu
  rw [hw.count,hw'.count] at h1
  omega

/-- A finite form of the four witness conditions, quantifying only over subfamilies. -/
def witnessTest (W : Family α) (A P : Finset α) : Prop :=
  P ⊆ support W \ A ∧
  (support W \ A).card = W.card + 1 ∧
  (∀ K ∈ W.powerset, K.Nonempty → K.card < (support K \ A).card) ∧
  ∀ K ∈ W.powerset, K ≠ W → K.card + 2 ≤ ((support K \ A) ∪ P).card

instance (W : Family α) (A P : Finset α) : Decidable (witnessTest W A P) := by
  unfold witnessTest
  infer_instance

theorem witness_of_test (h : witnessTest W A P) : Witness W A P :=
  ⟨h.1,h.2.1,fun _ hs => h.2.2.1 _ (mem_powerset.mpr hs),
    fun _ hs => h.2.2.2 _ (mem_powerset.mpr hs)⟩

/-- In (13.1) use c,r,a,b,p,q = 0,1,2,3,4,5. -/
def FRows : Family (Fin 6) := {{0,2,4}, {0,3,5}, {1,4,5}}
/-- In (13.1) use h,x,s,y,a,b,c = 0,1,2,3,4,5,6. -/
def QRows : Family (Fin 7) := {{2,1,4}, {0,4,5}, {2,5,6}, {0,6,3}}

set_option maxHeartbeats 1000000 in
theorem witness_examples :
    Witness FRows {0,1} {2,3} ∧ Witness FRows {2,3} {0,1} ∧
    Witness QRows {0,1} {2,3} ∧ Witness QRows {2,3} {0,1} := by
  refine ⟨witness_of_test ?_, witness_of_test ?_, witness_of_test ?_, witness_of_test ?_⟩
  all_goals decide +kernel

variable {β : Type*} [DecidableEq β]

def rowEmbedding (f : α ↪ β) : Finset α ↪ Finset β := ⟨Finset.map f, map_injective f⟩

theorem support_map (f : α ↪ β) (J : Family α) :
    support (J.map (rowEmbedding f)) = (support J).map f := by
  ext x
  simp only [support,mem_biUnion,mem_map,id_eq]
  constructor
  · rintro ⟨e,⟨d,hd,rfl⟩,he⟩
    obtain ⟨v,hv,heq⟩ := mem_map.mp (show x ∈ d.map f from he)
    exact ⟨v,⟨d,hd,hv⟩,heq⟩
  · rintro ⟨v,⟨d,hd,hv⟩,rfl⟩
    exact ⟨d.map f,⟨d,hd,rfl⟩,mem_map.mpr ⟨v,hv,rfl⟩⟩

theorem Witness.map (h : Witness W A P) (f : α ↪ β) :
    Witness (W.map (rowEmbedding f)) (A.map f) (P.map f) := by
  classical
  have lift : ∀ K ⊆ W.map (rowEmbedding f), ∃ I ⊆ W, K = I.map (rowEmbedding f) := by
    intro K hK
    refine ⟨W.filter (fun d => rowEmbedding f d ∈ K),filter_subset _ _,?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp (hK he)
      exact mem_map.mpr ⟨d,mem_filter.mpr ⟨hd,he⟩,rfl⟩
    · intro he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp hd).2
  constructor
  · rw [support_map,← Finset.map_sdiff,map_subset_map]
    exact h.terminals
  · rw [support_map,← Finset.map_sdiff,card_map,card_map]
    exact h.count
  · intro K hK hn
    obtain ⟨I,hi,rfl⟩ := lift K hK
    rw [support_map,← Finset.map_sdiff,card_map,card_map]
    exact h.strict I hi (map_nonempty.mp hn)
  · intro K hK hn
    obtain ⟨I,hi,rfl⟩ := lift K hK
    rw [support_map,← Finset.map_sdiff,← Finset.map_union,card_map,card_map]
    exact h.proper I hi (fun he => hn (congrArg _ he))

end JSP621.Exterior
