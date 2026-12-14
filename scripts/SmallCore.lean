import NoSmall
import JSP621.WeakNumerics

/- Uses Pan Arabica Systems' classification of tight systems, in particular
the labels of ten-point systems with a leaf. See ATTRIBUTION.md. -/
namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block

section General
variable {α : Type*} [DecidableEq α] {C O : System α} {u : Occ α}

/-- In a tight critical system a scored occurrence is intact. Its deletion
removes precisely the six base edges and seven interior vertices. The count
of residual edges excludes positive scores in tight systems with m = n − 2. -/
theorem tight_score [Infinite α] (ha : InA C) (hs : Sparse C) (r : Critical C)
    (tight : 3 * (verts C).card + 2 * C.card = 11 * tau C)
    (hv : Valid O C u) (hpos : 0 < score C u.1 u.2) :
    score C u.1 u.2 = 2 ∧ (7 ≤ C.card → C.card + 3 ≤ (verts C).card) := by
  obtain ⟨_,hb,k,g,hg,he,hi⟩ := hv
  rw [he] at hb
  rw [he,hi] at hpos ⊢
  change 0 < 2 - (contacts C k g).card at hpos
  have dt := Block.drop r ha.edges_nonempty hg hb (by omega)
  have sub := del_subset C (inside g)
  have hd := sparse_inequality (ha.mono sub) (sparse_subset hs sub)
  have hn := card_verts_eq_del (interior_support hb)
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have hgone : edges k g ⊆ C \ del C (inside g) := gone hb (Subset.refl _)
  have h6 : (edges k g).card = 6 := by
    unfold edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hcard := card_le_card hgone
  have ce := card_sdiff_add_card_eq_card sub
  have heq : edges k g = C \ del C (inside g) := eq_of_subset_of_card_le hgone (by omega)
  constructor
  · have hz : contacts C k g = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨e,x⟩ hm
      obtain ⟨he,hx⟩ := mem_sigma.mp hm
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      apply hn
      rw [heq]
      exact mem_sdiff.mpr ⟨he,fun h => disjoint_left.mp (mem_filter.mp h).2
        (mem_inter.mp hx).1 (mem_inter.mp hx).2⟩
    change 2 - (contacts C k g).card = 2
    rw [hz,card_empty,Nat.sub_zero]
  · intro hm
    rw [heq] at h6
    have hd' := sparse_count (ha.mono sub) (sparse_subset hs sub)
      (card_pos.mp (show 0 < (del C (inside g)).card by omega))
    omega

theorem tight_no_score [Infinite α] (ha : InA C) (hs : Sparse C) (r : Critical C)
    (tight : 3 * (verts C).card + 2 * C.card = 11 * tau C)
    (mass : 7 ≤ C.card) (dense : (verts C).card ≤ C.card + 2)
    (hv : Valid O C u) : score C u.1 u.2 = 0 := by
  by_contra! h
  have := (tight_score ha hs r tight hv (Nat.pos_of_ne_zero h)).2 mass
  omega

theorem valid_score_le {P : Finset (Occ α)} (hp : Maximizing O C P) (hv : Valid O C u) :
    score C u.1 u.2 ≤ amount C P := by
  have h := hp.2.2 {u} ⟨by simpa using hv, by simp⟩
  simpa [amount,total] using h

end General

open PA757.Review.Tables
variable {O C : System ℝ}

private def gridEdges (G : Grid) : System ℕ := (G.map List.toFinset).toFinset

private theorem grid_image (G : Grid) (f : ℕ → ℝ) :
    build f G = (gridEdges G).image (Finset.image f) := by
  ext e
  simp [gridEdges,put,List.toFinset_map]

private def perm (l : List ℕ) (i : ℕ) := l[i]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem grid_block {G : Grid} (h : G ∈ highAtoms) :
    ∃ k : Fin 3, ∃ p : ℕ → ℕ, gridEdges G = insert {0,1,2} (edges k p) ∧
      (ends ∪ interior).image p ⊆ range 10 ∧
      ((ends ∪ interior).image p).card = (ends ∪ interior).card ∧
      Disjoint ({0,1,2} : Finset ℕ) (inside p) := by
  simp only [highAtoms,atomTens,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨2,perm [0,1,2,5,8,3,6,4,9,7], by decide +kernel⟩
  · exact ⟨0,perm [0,2,1,7,8,3,5,6,4,9], by decide +kernel⟩
  · exact ⟨1,perm [0,1,2,8,6,7,9,5,3,4], by decide +kernel⟩

/-- Each of the three labelled atoms is an intact block plus the leaf
triple. The image of the interior avoids that triple. -/
theorem ten_leaf_score (a : Admissible C) (c : Connected C) (sub : C ⊆ O)
    (b : slack C = 0) (n : (verts C).card = 10) (leaf : ∃ x, deg C x = 1) :
    ∃ u : Occ ℝ, Valid O C u ∧ score C u.1 u.2 = 2 := by
  obtain ⟨G,hG,f,hf⟩ := ten_with_leaf a c b n leaf
  obtain ⟨k,p,he,hr,hc,hd⟩ := grid_block hG
  have bound : ∀ i ∈ ends ∪ interior, p i ∈ range 10 :=
    fun i hi => hr (mem_image_of_mem _ hi)
  have hg : Set.InjOn (f ∘ p) ↑(ends ∪ interior) := by
    intro i hi j hj h
    exact card_image_iff.mp hc hi hj (hf.inj (bound i hi) (bound j hj) h)
  let F : Finset ℕ := {0,1,2}
  have eq : C = insert (F.image f) (edges k (f ∘ p)) := by
    rw [hf.eq,grid_image,he,image_insert]
    apply congrArg (insert (F.image f))
    simp only [edges,image_image,Function.comp_def]
  have dis : Disjoint (F.image f) (inside (f ∘ p)) := by
    apply disjoint_left.mpr
    intro x hx hi
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hji⟩ := mem_image.mp hi
    have hi10 : i ∈ range 10 := (by decide : F ⊆ range 10) hi'
    have hpi : p j = i := hf.inj (bound j (mem_union_right _ hj)) hi10 hji
    exact disjoint_left.mp hd hi' (hpi ▸ mem_image_of_mem p hj)
  have hb : edges k (f ∘ p) ⊆ C := eq.symm ▸ subset_insert _ _
  have hz : contacts C k (f ∘ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,x⟩ hm
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,hout⟩ := mem_sdiff.mp he
    rw [eq] at he
    have heq := (mem_insert.mp he).resolve_right hout
    exact disjoint_left.mp dis (heq ▸ (mem_inter.mp hx).1) (mem_inter.mp hx).2
  refine ⟨(edges k (f ∘ p),inside (f ∘ p)),⟨hb.trans sub,hb,k,f ∘ p,hg,rfl,rfl⟩,?_⟩
  change 2 - (contacts C k (f ∘ p)).card = 2
  rw [hz,card_empty,Nat.sub_zero]

/-- The unweighted local bound and the rigidity clause of Liu's Lemma 5
hold for every critical connected AP piece on at most fourteen vertices. -/
theorem small_core (a : Admissible C) (c : Connected C) (r : Critical C)
    (sub : C ⊆ O) (hn : (verts C).card ≤ 14) : Core unitCost O C := by
  intro P hp
  unfold excess
  by_cases hv : value unitCost C ≤ 1
  · refine ⟨Or.inl (by omega),?_⟩
    intro he u hu
    have hpos := hp.2.1 u hu
    have hle := valid_score_le hp (hp.1.1 u hu)
    omega
  have ht := sparse_inequality a.ha a.hs
  have hm := sparse_count a.ha a.hs c.1
  have h2 := r.twice_tau a.ha.edges_nonempty c
  rw [ordinary_value] at hv
  have ub : tau C ≤ 6 := by omega
  have cases : ((verts C).card = 10 ∧ C.card = 7 ∧ tau C = 4) ∨
      ((verts C).card = 14 ∧ C.card = 12 ∧ tau C = 6) := by
    interval_cases tau C <;> omega
  have tight : 3 * (verts C).card + 2 * C.card = 11 * tau C := by omega
  have hv' : value unitCost C = 2 := by rw [ordinary_value]; omega
  have rigid : ∀ u ∈ P, score C u.1 u.2 = 2 :=
    fun u hu => (tight_score a.ha a.hs r tight (hp.1.1 u hu) (hp.2.1 u hu)).1
  refine ⟨?_,fun _ => rigid⟩
  rcases P.eq_empty_or_nonempty with hP | ⟨u,hu⟩
  · have hz : amount C P = 0 := by simp [hP,amount,total]
    have b : slack C = 0 := by unfold slack; omega
    by_cases leaf : ∃ x, deg C x = 1
    · have h10 := (all_tight 14 C a c b hn).2 leaf
      obtain ⟨u,hu,h2⟩ := ten_leaf_score a c sub b (by omega) leaf
      have := valid_score_le hp hu
      omega
    refine Or.inr ⟨hv',hz,tight_pairs a.ha a.hs tight ?_ r⟩
    intro x hx
    have := one_le_deg hx
    have hne : deg C x ≠ 1 := fun h => leaf ⟨x,h⟩
    omega
  have hle := valid_score_le hp (hp.1.1 u hu)
  rw [rigid u hu] at hle
  exact Or.inl (by omega)

#print axioms tight_score
#print axioms tight_no_score
#print axioms ten_leaf_score
#print axioms small_core
end JSP621
