module
public import JSP621.Marks

/-!
For two inserted demands, separate out the end position already paid
by each demand. Each base has at most one remaining exterior incidence.
On side components the entire old incidence set fits this budget.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O G C : System α} {a b : Occ α}
  {f j : Finset α} {u v x y p q : α}

def markPositions (a b : Occ α) (p q : α) (G K : System α) (V : Finset α) :
    Finset (Position α) :=
  positions a.1 (V.erase p) ∪ positions b.1 (V.erase q) ∪ positions (G \ K) V

theorem mark_point {V : Finset α} {i : Position α}
    (hi : i ∈ markPositions a b p q G K V) : i.2 ∈ V := by
  rw [markPositions,mem_union,mem_union] at hi
  rcases hi with (h|h)|h
  · exact mem_of_mem_erase (mem_inter.mp (mem_sigma.mp h).2).2
  · exact mem_of_mem_erase (mem_inter.mp (mem_sigma.mp h).2).2
  exact (mem_inter.mp (mem_sigma.mp h).2).2

theorem mark_mono {V W : Finset α} (hs : V ⊆ W) :
    markPositions a b p q G K V ⊆ markPositions a b p q G K W := by
  have aux : ∀ D : System α, ∀ U U', U ⊆ U' → positions D U ⊆ positions D U' := by
    intro D U U' h i hi
    obtain ⟨he,hx⟩ := mem_sigma.mp hi
    exact mem_sigma.mpr ⟨he,inter_subset_inter (Subset.refl _) h hx⟩
  exact union_subset_union (union_subset_union (aux _ _ _ (erase_subset_erase _ hs))
    (aux _ _ _ (erase_subset_erase _ hs))) (aux _ _ _ hs)

/-- Charging an end removes one of the two exterior positions. -/
theorem Valid.away_erase (ha : Valid O H a) (hp : p ∈ verts a.1 \ a.2)
    {V : Finset α} (hd : Disjoint V a.2) :
    (positions a.1 (V.erase p)).card ≤ 1 := by
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  obtain ⟨e,he,hpe⟩ := in_verts_iff.mp hp
  have hdis : Disjoint (insert p V) a.2 := disjoint_insert_left.mpr ⟨hp',hd⟩
  let i : Position α := ⟨e,p⟩
  have hi : i ∉ positions a.1 (V.erase p) := by
    intro hi
    exact (mem_erase.mp (mem_inter.mp (mem_sigma.mp hi).2).2).1 rfl
  have hs : insert i (positions a.1 (V.erase p)) ⊆ positions a.1 (insert p V) := by
    apply insert_subset
    · exact mem_sigma.mpr ⟨he,mem_inter.mpr ⟨hpe,mem_insert_self _ _⟩⟩
    intro b hb
    obtain ⟨hb,hv⟩ := mem_sigma.mp hb
    exact mem_sigma.mpr ⟨hb,mem_inter.mpr ⟨(mem_inter.mp hv).1,
      mem_insert_of_mem (mem_of_mem_erase (mem_inter.mp hv).2)⟩⟩
  have h := (card_le_card hs).trans (ha.away hdis)
  rw [card_insert_of_notMem hi] at h
  omega

theorem mark_support (r : Replacement H a b f j u v p q)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q)) :
    verts K ⊆ verts (exterior H a b) := by
  refine (verts_mono hk).trans ?_
  unfold replaceTwo
  rw [verts_insert,verts_insert]
  exact union_subset r.supportA (union_subset r.supportB (Subset.refl _))

theorem mark_bases (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q)) :
    (positions a.1 ((verts K).erase p) ∪ positions b.1 ((verts K).erase q)).card ≤ 2 := by
  have hd := (disjoint_verts_del H (a.2 ∪ b.2)).mono_left (mark_support r hk)
  exact (card_union_le _ _).trans (Nat.add_le_add
    (s.first.valid.away_erase r.endA (hd.mono_right subset_union_left))
    (s.second.valid.away_erase r.endB (hd.mono_right subset_union_right)))

theorem mark_total (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q)) :
    ∑ C ∈ comps K, (markPositions a b p q (exterior H a b) K (verts C)).card ≤
      2 + 3 * (exterior H a b \ K).card := by
  let J := exterior H a b \ K
  let D := fun C => markPositions a b p q (exterior H a b) K (verts C)
  have hd : (comps K : Set (System α)).PairwiseDisjoint D := by
    intro C hC B hB hn
    apply disjoint_left.mpr
    intro i hi hi'
    exact disjoint_left.mp (disjoint_verts_of_comps hC hB hn) (mark_point hi) (mark_point hi')
  have hs : (comps K).biUnion D ⊆ markPositions a b p q (exterior H a b) K (verts K) := by
    intro i hi
    obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
    exact mark_mono (verts_mono (isClosedIn_of_mem_comps hC).1) hi
  have hj : (positions J (verts K)).card ≤ 3 * J.card := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ verts K).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e he => (card_le_card inter_subset_left).trans
        (h3 e (mem_filter.mp (mem_sdiff.mp he).1).1)
    simpa [mul_comm] using h
  change ∑ C ∈ comps K, (D C).card ≤ _
  rw [← card_biUnion hd]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add (mark_bases s r hk) hj)

theorem mark_side (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K)
    (hC : C ∈ comps K) (hna : armEdge f u p ∉ C) (hnb : armEdge j v q ∉ C) :
    C ⊆ exterior H a b ∧ C ⊂ H ∧
      incidences H C ⊆ markPositions a b p q (exterior H a b) K (verts C) := by
  have hs : C ⊆ exterior H a b := by
    intro e he
    have h := hk ((isClosedIn_of_mem_comps hC).1 he)
    exact (mem_insert.mp ((mem_insert.mp h).resolve_left (fun h => hna (h ▸ he)))).resolve_left
      (fun h => hnb (h ▸ he))
  have hproper : C ⊂ H :=
    ⟨hs.trans (del_subset H _),fun h => (mem_sdiff.mp r.outsideA).2
      (hs (h (mem_sdiff.mp r.outsideA).1))⟩
  refine ⟨hs,hproper,?_⟩
  intro i hi
  obtain ⟨he,hx⟩ := mem_sigma.mp (component_positions hC hi)
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨hx,hv⟩ := mem_inter.mp hx
  have ht : i.2 ∉ a.2 ∪ b.2 :=
    disjoint_left.mp (disjoint_verts_del H _) (verts_mono hs hv)
  have hA : i.2 ∉ armEdge f u p := fun h => hna ((isClosedIn_of_mem_comps hC).2 _ ha
    (not_disjoint_iff.mpr ⟨_,h,hv⟩))
  have hB : i.2 ∉ armEdge j v q := fun h => hnb ((isClosedIn_of_mem_comps hC).2 _ hb
    (not_disjoint_iff.mpr ⟨_,h,hv⟩))
  by_cases hG : i.1 ∈ exterior H a b
  · exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hG,hn⟩,mem_inter.mpr ⟨hx,hv⟩⟩)
  have hr : i.1 ∈ H \ exterior H a b := mem_sdiff.mpr ⟨he,hG⟩
  rw [r.removed,mem_union,mem_union,mem_insert,mem_singleton] at hr
  apply mem_union_left
  rcases hr with (h|h)|(h|h)
  · exact mem_union_left _ (mem_sigma.mpr ⟨h,mem_inter.mpr ⟨hx,mem_erase.mpr
      ⟨fun eq => hA (mem_insert.mpr (Or.inl eq)),hv⟩⟩⟩)
  · exact mem_union_right _ (mem_sigma.mpr ⟨h,mem_inter.mpr ⟨hx,mem_erase.mpr
      ⟨fun eq => hB (mem_insert.mpr (Or.inl eq)),hv⟩⟩⟩)
  · rw [h] at hx
    exact (hA (mem_insert_of_mem (mem_erase.mpr
      ⟨fun eq => ht (mem_union_left _ (eq.symm ▸ s.first.inside)),hx⟩))).elim
  rw [h] at hx
  exact (hB (mem_insert_of_mem (mem_erase.mpr
    ⟨fun eq => ht (mem_union_right _ (eq.symm ▸ s.second.inside)),hx⟩))).elim

theorem mark_slots (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (P : Finset (System α)) (hp : P ⊆ comps K)
    (hside : ∀ C ∈ P, armEdge f u p ∉ C ∧ armEdge j v q ∉ C)
    (c : System α → ℕ) (cap : ∀ C ∈ P, Slots H C (c C)) :
    (∑ C ∈ P, c C) ≤ (exterior H a b \ K).card + 1 := by
  rcases P.eq_empty_or_nonempty with he|he
  · simp [he]
  have hs := fun C hC => mark_side s r hk ha hb (hp hC) (hside C hC).1 (hside C hC).2
  have hcap := strict_matching hc hne crit P c he
    (fun C hC => ⟨nonempty_of_mem_comps (hp hC),(hs C hC).2.1⟩)
    (fun _ hC _ hD hn => disjoint_verts_of_comps (hp hC) (hp hD) hn)
    (fun _ hC => (cap _ hC).capacity)
  let B := positions a.1 ((verts K).erase p) ∪ positions b.1 ((verts K).erase q)
  have hl : P.biUnion (links H) ⊆ (exterior H a b \ K) ∪ B.image Sigma.fst := by
    intro e h
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp h
    obtain ⟨he,z,hz⟩ := mem_filter.mp he
    have hi : (⟨e,z⟩ : Position α) ∈ incidences H C := mem_sigma.mpr ⟨he,hz⟩
    have hm := mark_mono (verts_mono (isClosedIn_of_mem_comps (hp hC)).1) ((hs C hC).2.2 hi)
    rcases mem_union.mp hm with h|h
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,z⟩,h,rfl⟩)
    exact mem_union_left _ (mem_sigma.mp h).1
  have hh : (B.image Sigma.fst).card ≤ 2 := card_image_le.trans (mark_bases s r hk)
  have hu := (card_le_card hl).trans (card_union_le _ _)
  exact Nat.le_of_lt_succ (hcap.trans_le (by omega))

end JSP621.Score
