module

public import Solution
public import JSP621.OverlapCoverage

/-!
Liu §10.1, reduction to the normalized overlap table. For F and Q the
sum of degrees on the distinguished triple is at least m + 1. Double
counting those incidences in the union bounds its order by ten. At
that size no quartic vertex can have an avoiding copy.
-/

@[expose] public section

namespace JSP621.Obstruction.Overlap

open E757 Block Finset

variable {α : Type*} [DecidableEq α] {A B U : Finset (Finset α)} {T : Finset α}

theorem incidence_sum (A : Finset (Finset α)) (T : Finset α) :
    ∑ x ∈ T, deg A x = ∑ e ∈ A, (T ∩ e).card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.card_filter]
  congr 1

theorem size_bound (ha : T ∈ A) (hb : T ∈ B) (hl : IsL3 (A ∪ B))
    (hd : ∀ x ∈ T, deg (A ∪ B) x ≤ 3)
    (hA : A.card + 1 ≤ ∑ x ∈ T, deg A x)
    (hB : B.card + 1 ≤ ∑ x ∈ T, deg B x) :
    (A ∪ B).card ≤ 9 := by
  have ht : T ∈ A ∪ B := mem_union_left _ ha
  have ht' : T ∈ A ∩ B := mem_inter.mpr ⟨ha,hb⟩
  have hc := hl.card3 T ht
  have hu := Finset.sum_le_sum hd
  rw [Finset.sum_const, smul_eq_mul, hc, incidence_sum] at hu
  rw [incidence_sum] at hA hB
  have hi : ∑ e ∈ (A ∩ B).erase T, (T ∩ e).card ≤ ∑ _e ∈ (A ∩ B).erase T, 1 := by
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hne, he⟩ := mem_erase.mp he
    exact hl.linear T ht e (mem_union_left _ (mem_inter.mp he).1) hne.symm
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_erase_of_mem ht'] at hi
  have h : (∑ e ∈ A ∪ B, (T ∩ e).card) + (∑ e ∈ A ∩ B, (T ∩ e).card) =
      (∑ e ∈ A, (T ∩ e).card) + (∑ e ∈ B, (T ∩ e).card) := Finset.sum_union_inter
  rw [← Finset.sum_erase_add _ _ ht', inter_self, hc] at h
  have := Finset.card_union_add_card_inter A B
  have hp : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨_,ht'⟩
  omega

/-- A copy avoiding a degree-four point would have at least five edges
but could use only seven points. Every other vertex remains after deletion. -/
theorem subcubic (hl : IsL3 U) (hu : U.card ≤ 9) (hgap : (verts U).card = U.card + 1)
    (hmin : ∀ i ∈ verts U, 2 ≤ deg U i)
    (havoid : ∀ v, 4 ≤ deg U v → ∃ W ⊆ del U {v},
      5 ≤ W.card ∧ (verts W).card = W.card + 2) (v : α) : deg U v ≤ 3 := by
  by_contra! hd
  obtain ⟨W, hw, hc, hv⟩ := havoid v hd
  have he := card_eq_card_del_add_deg U v
  have hle := card_le_card hw
  have heq := eq_of_subset_of_card_le hw (by omega)
  have hsub : verts U ⊆ insert v (verts (del U {v})) := by
    intro i hi
    by_cases hiv : i = v
    · exact mem_insert.mpr (.inl hiv)
    refine mem_insert.mpr (.inr ?_)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (hmin i hi)
    obtain ⟨ha,hia⟩ := mem_filter.mp ha
    obtain ⟨hb,hib⟩ := mem_filter.mp hb
    by_cases hva : v ∈ a
    · have hvb : v ∉ b := by
        intro hvb
        exact (hl.linear _ ha _ hb hab).not_gt (one_lt_card.mpr
          ⟨i, mem_inter.mpr ⟨hia,hib⟩, v, mem_inter.mpr ⟨hva,hvb⟩, hiv⟩)
      exact mem_verts_of_mem (mem_del_of_not_mem hb hvb) hib
    · exact mem_verts_of_mem (mem_del_of_not_mem ha hva) hia
  have hx := (card_le_card hsub).trans (card_insert_le _ _)
  rw [← heq] at hx
  omega

theorem anchor_load : ∀ A ∈ ({five,six} : Finset (Finset (Finset ℕ))), ∀ T ∈ A,
    A.card + 1 ≤ ∑ x ∈ T, valence A x := by
  decide +kernel

theorem deg_disjoint {A X : Finset (Finset α)} (h : Disjoint A X) (i : α) :
    deg (A ∪ X) i = deg A i + deg X i := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem compact {A X : Finset (Finset ℕ)} (ha : A ∈ ({five,six} : Finset (Finset (Finset ℕ))))
    (hd : Disjoint A X) (y : Fin 3) (hv : verts (A ∪ X) = verts A ∪ fresh y)
    (hg : (verts (A ∪ X)).card = (A ∪ X).card + 1) (hl : IsL3 (A ∪ X))
    (hmin : ∀ i ∈ verts (A ∪ X), 2 ≤ deg (A ∪ X) i)
    (hmax : ∀ i, deg (A ∪ X) i ≤ 3) : X ∈ extensions A := by
  have aux : ∀ W ∈ ({five,six} : Finset (Finset (Finset ℕ))),
      (∀ i ∈ rim, 2 ≤ valence W i) ∧
      (∀ i ∈ W.biUnion id, i ∉ rim → 3 ≤ valence W i) ∧
      (∀ z : Fin 3, (W.biUnion id ∪ fresh z).card = W.card + 2 + z.val ∧
        ∀ i ∈ fresh z, valence W i = 0) := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := aux _ ha
  have hcard := (h3 y).1
  change (verts A ∪ fresh y).card = _ at hcard
  rw [hv, card_union_of_disjoint hd] at hg
  have hxc : X.card = y.val + 1 := by omega
  have hlin : ∀ e ∈ X, ∀ f ∈ X, e ≠ f → (e ∩ f).card ≤ 1 :=
    fun e he f hf hne => hl.linear e (mem_union_right _ he) f (mem_union_right _ hf) hne
  have hdeg (i : ℕ) : valence A i + valence X i ≤ 3 := by
    change deg A i + deg X i ≤ 3
    rw [← deg_disjoint hd]
    exact hmax i
  apply coverage _ ha y X (mem_powersetCard.mpr ⟨?_,hxc⟩)
  · refine ⟨?_, fun i hi => by have := h1 i hi; have := hdeg i; omega, hlin⟩
    intro i hi
    have h := hmin i (hv.symm ▸ mem_union_right (verts A) hi)
    rw [deg_disjoint hd] at h
    change 2 ≤ valence A i + valence X i at h
    rw [(h3 y).2 i hi, zero_add] at h
    exact h
  · intro e he
    have he' : e ∈ A ∪ X := mem_union_right _ he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hl.card3 e he'⟩,
      fun f hf => hl.linear e he' f (mem_union_left _ hf) (fun eq =>
        disjoint_left.mp hd hf (eq ▸ he))⟩
    intro i hi
    have hi' := mem_verts_of_mem he' hi
    rw [hv] at hi'
    rcases mem_union.mp hi' with hic | hic
    · by_cases hir : i ∈ rim
      · exact mem_union_left _ hir
      have hpos : 0 < valence X i := card_pos.mpr ⟨e, mem_filter.mpr ⟨he,hi⟩⟩
      have := h2 i hic hir
      have := hdeg i
      omega
    · exact mem_union_right _ hic

theorem K_common : (∀ i ∈ nine \ contacts, valence K i = 3) ∧
    ∀ W ∈ K.powerset, (W.card = 5 ∨ W.card = 6) → shape W →
      nine \ contacts ⊆ W.biUnion id := by
  decide +kernel

/-- A shared vertex in a subcubic union of minimum-degree-two systems
lies on a shared edge. In gap one, there must be at least two shared edges. -/
theorem shared_edges (ha : T ∈ A) (hb : T ∈ B) (ht : T.card = 3)
    (hA : (verts A).card = A.card + 2) (hB : (verts B).card = B.card + 2)
    (hg : (verts (A ∪ B)).card = (A ∪ B).card + 1)
    (hma : ∀ i ∈ verts A, 2 ≤ deg A i) (hmb : ∀ i ∈ verts B, 2 ≤ deg B i)
    (hmax : ∀ i, deg (A ∪ B) i ≤ 3) : 2 ≤ (A ∩ B).card := by
  have hsub : verts A ∩ verts B ⊆ verts (A ∩ B) := by
    intro i hi
    obtain ⟨hiA,hiB⟩ := mem_inter.mp hi
    have hp : 0 < deg (A ∩ B) i := by
      have hd : deg (A ∪ B) i + deg (A ∩ B) i = deg A i + deg B i := by
        unfold deg
        rw [filter_union, filter_inter_distrib]
        exact card_union_add_card_inter _ _
      have h1 := hma i hiA
      have h2 := hmb i hiB
      have h3 := hmax i
      omega
    obtain ⟨e, he⟩ := card_pos.mp hp
    exact mem_verts_of_mem (mem_filter.mp he).1 (mem_filter.mp he).2
  by_contra! hn
  have he : {T} = A ∩ B := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,hb⟩)) (by rw [card_singleton]; omega)
  have hle := card_le_card hsub
  rw [← he, verts_singleton, ht] at hle
  rw [verts_union] at hg
  have := card_union_add_card_inter (verts A) (verts B)
  have hp := card_union_add_card_inter A B
  have hpos : 0 < (A ∩ B).card := card_pos.mpr ⟨T,mem_inter.mpr ⟨ha,hb⟩⟩
  omega

/-- Classification in normalized coordinates. A is a larger copy and T
its distinguished triple. Fresh labels are 8 and then 9. No restriction
on the order of the points of B, or on its embedding, is required. -/
theorem normalized {A B : Finset (Finset ℕ)} {T : Finset ℕ}
    (hfirst : (A = five ∧ T ∈ ({spoke,row} : Finset (Finset ℕ))) ∨
      (A = six ∧ T = spoke))
    (hb : T ∈ B) (hshape : shape B) (hsize : 5 ≤ B.card ∧ B.card ≤ A.card)
    (hload : B.card + 1 ≤ ∑ x ∈ T, deg B x)
    (hl : IsL3 (A ∪ B)) (ht : ∀ x ∈ T, deg (A ∪ B) x ≤ 3)
    (hg : (verts (A ∪ B)).card = (A ∪ B).card + 1)
    (havoid : ∀ v, 4 ≤ deg (A ∪ B) v → ∃ W ⊆ del (A ∪ B) {v},
      5 ≤ W.card ∧ (verts W).card = W.card + 2)
    (hlab : ∀ y : Fin 3, (A ∪ B).card = A.card + y.val + 1 →
      verts (A ∪ B) = verts A ∪ fresh y) :
    A ∪ B = K ∨ witness ((A ∪ B).erase T) := by
  have hAt : A ∈ ({five,six} : Finset (Finset (Finset ℕ))) ∧ T ∈ A := by
    rcases hfirst with ⟨rfl,h⟩ | ⟨rfl,rfl⟩
    · exact ⟨by decide, (show ({spoke,row} : Finset (Finset ℕ)) ⊆ five by decide) h⟩
    · decide
  obtain ⟨ha,hat⟩ := hAt
  have hx : ∀ Z ∈ ({five,six} : Finset (Finset (Finset ℕ))),
      Z.card ≤ 6 ∧ shape Z := by decide +kernel
  obtain ⟨has,ha'⟩ := hx A ha
  have hm : ∀ i ∈ verts (A ∪ B), 2 ≤ deg (A ∪ B) i := by
    rw [verts_union]
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (ha'.2.1 i h).trans (deg_mono subset_union_left i)
    · exact (hshape.2.1 i h).trans (deg_mono subset_union_right i)
  have hu := size_bound hat hb hl ht (anchor_load A ha T hat) hload
  have hmax := subcubic hl hu hg hm havoid
  have hk := shared_edges hat hb (hl.card3 T (mem_union_left _ hat)) ha'.1 hshape.1
    hg ha'.2.1 hshape.2.1 hmax
  have hp := card_union_add_card_inter A B
  have hlow : A.card + 1 ≤ (A ∪ B).card := by
    have hsub : verts A ⊆ verts (A ∪ B) := by
      rw [verts_union]
      exact subset_union_left
    have := card_le_card hsub
    have hga : (verts A).card = A.card + 2 := ha'.1
    omega
  have hhigh : (A ∪ B).card ≤ A.card + 3 := by
    by_cases hh : A.card = 6
    · omega
    · omega
  let y : Fin 3 := ⟨(A ∪ B).card - A.card - 1, by omega⟩
  have hy : (A ∪ B).card = A.card + y.val + 1 := by simp only [y]; omega
  have hdx : Disjoint A (B \ A) :=
    disjoint_left.mpr fun _ he hx => (mem_sdiff.mp hx).2 he
  have hux : A ∪ (B \ A) = A ∪ B := by ext; simp
  have hext : B \ A ∈ extensions A := by
    apply compact ha hdx y
    · rw [hux]; exact hlab y hy
    · rw [hux]; exact hg
    · rw [hux]; exact hl
    · rw [hux]; exact hm
    · rw [hux]; exact hmax
  have h2 : second A T (B \ A) := by
    have hrec : (B \ A) ∪ (B ∩ A) = B := sdiff_union_inter _ _
    have hc := card_sdiff_add_card_inter B A
    exact ⟨B ∩ A, mem_powerset.mpr inter_subset_right,
      mem_inter.mpr ⟨hb,hat⟩, hsize.1.trans hc.ge, hc.le.trans hsize.2, hrec.symm ▸ hshape⟩
  rw [← hux]
  rcases hfirst with ⟨rfl,h⟩ | ⟨rfl,rfl⟩
  · exact .inr (check_F T h _ hext h2)
  · exact check_Q _ hext h2

end JSP621.Obstruction.Overlap
