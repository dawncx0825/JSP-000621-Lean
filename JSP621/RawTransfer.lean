module
public import JSP621.MarkedPair

/-!
Restore both defective blocks after retaining their original extra
edges. Outside the old exterior, these two edges introduce only leaves.
Consequently every block interior in a reduction is still exterior.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O G C : System α} {a b d : Occ α}
  {f j : Finset α} {u v x y p q : α}

def rawPos (H G K C : System α) := positions (H \ K) (verts C ∩ verts G)

theorem raw_subset (s : Blocked O H a b f j u v x y) :
    replaceTwo H a b f j ⊆ H :=
  insert_subset (mem_sdiff.mp s.first.extra).1 (insert_subset (mem_sdiff.mp s.second.extra).1
    (del_subset H _))

theorem raw_support (s : Blocked O H a b f j u v x y)
    (r : Replacement H a b f j u v p q) (hk : K ⊆ replaceTwo H a b f j)
    (hd : Valid O K d) : d.2 ⊆ verts (exterior H a b) := by
  intro z hz
  by_contra bad
  have ha : z ∈ f → z = u := fun h => by
    by_contra hn
    exact bad (r.supportA (mem_insert_of_mem (mem_erase.mpr ⟨hn,h⟩)))
  have hb : z ∈ j → z = v := fun h => by
    by_contra hn
    exact bad (r.supportB (mem_insert_of_mem (mem_erase.mpr ⟨hn,h⟩)))
  have h : ∀ e ∈ K.filter (z ∈ ·), (e = f ∧ z = u) ∨ (e = j ∧ z = v) := by
    intro e he
    obtain ⟨he,hze⟩ := mem_filter.mp he
    have hm := hk he
    simp only [replaceTwo,mem_insert] at hm
    rcases hm with he|he|he
    · exact Or.inl ⟨he,ha (he ▸ hze)⟩
    · exact Or.inr ⟨he,hb (he ▸ hze)⟩
    exact (bad (mem_verts_of_mem he hze)).elim
  have hu : u ≠ v := fun e =>
    disjoint_left.mp s.dis s.first.inside (e.symm ▸ s.second.inside)
  have low : deg K z ≤ 1 := by
    apply card_le_one.mpr
    intro e he i hi
    have := h e he
    have := h i hi
    grind
  have := hd.degree hz
  omega

theorem raw_total (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card = 3) (_hk : K ⊆ replaceTwo H a b f j)
    (ha : f ∈ K) (hb : j ∈ K) :
    ∑ C ∈ comps K, (rawPos H (exterior H a b) K C).card ≤
      4 + 3 * (exterior H a b \ K).card := by
  let G := exterior H a b
  let V := verts G
  let J := G \ K
  have hd : (comps K : Set (System α)).PairwiseDisjoint (rawPos H G K) :=
    disjoint_positions (H \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ V) from fun _ hc _ hd hne =>
        (disjoint_verts_of_comps hc hd hne).mono inter_subset_left inter_subset_left)
  have hx : Disjoint V (a.2 ∪ b.2) := disjoint_verts_del H _
  have hbase : (positions a.1 V ∪ positions b.1 V).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add
      (s.first.valid.away (hx.mono_right subset_union_left))
      (s.second.valid.away (hx.mono_right subset_union_right)))
  have hj : (positions J V).card ≤ 3 * J.card := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ V).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e he => (card_le_card inter_subset_left).trans
        (h3 e (mem_filter.mp (mem_sdiff.mp he).1).1).le
    simpa [mul_comm] using h
  have hs : (comps K).biUnion (rawPos H G K) ⊆
      positions a.1 V ∪ positions b.1 V ∪ positions J V := by
    intro i hi
    obtain ⟨C,_,hm⟩ := mem_biUnion.mp hi
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have h' : i.2 ∈ i.1 ∩ V := inter_subset_inter (Subset.refl _) inter_subset_right hx
    by_cases hG : i.1 ∈ G
    · exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hG,hn⟩,h'⟩)
    have hr : i.1 ∈ H \ exterior H a b := mem_sdiff.mpr ⟨he,hG⟩
    rw [r.removed,mem_union,mem_union,mem_insert,mem_singleton] at hr
    apply mem_union_left
    rcases hr with (h|h)|(h|h)
    · exact mem_union_left _ (mem_sigma.mpr ⟨h,h'⟩)
    · exact mem_union_right _ (mem_sigma.mpr ⟨h,h'⟩)
    · exact (hn (h.symm ▸ ha)).elim
    exact (hn (h.symm ▸ hb)).elim
  rw [← card_biUnion hd]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add hbase hj)

theorem raw_restore_one (s : Blocked O H a b f j u v x y)
    (r : Replacement H a b f j u v p q) (_h3 : ∀ e ∈ H, e.card = 3)
    (hk : K ⊆ replaceTwo H a b f j) (_ha : f ∈ K) (_hb : j ∈ K)
    (hC : C ∈ comps K) {Q : Finset (Occ α)} (hQ : Family O C Q) :
    amount C Q ≤ amount H Q + (rawPos H (exterior H a b) K C).card := by
  have hc := (isClosedIn_of_mem_comps hC).1
  obtain ⟨D,hdis,hD⟩ := charges (F := Prod.fst) (hc.trans (hk.trans (raw_subset s)))
    (fun d hd => (hQ.1 d hd).2.1) hQ.2
  have he : amount H Q + (Q.biUnion D).card = amount C Q := by
    unfold amount total
    rw [card_biUnion hdis, ← sum_add_distrib]
    exact sum_congr rfl fun d hd => (hD d hd).2
  have hs : Q.biUnion D ⊆ rawPos H (exterior H a b) K C := by
    intro i hi
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
    have hv := hQ.1 d hd
    have hm := (hD d hd).1 hi
    have hp : i ∈ incidences H C := positions_subset _ hv.support hm
    have hg := raw_support s r (hc.trans hk) hv (mem_inter.mp (mem_sigma.mp hm).2).2
    exact mem_sigma.mpr ⟨(mem_sigma.mp (component_positions hC hp)).1,
      mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,mem_inter.mpr ⟨point_mem hp,hg⟩⟩⟩
  rw [← he]
  exact Nat.add_le_add_left (card_le_card hs) _

theorem raw_restore_join (s : Blocked O H a b f j u v x y)
    (r : Replacement H a b f j u v p q) (_h3 : ∀ e ∈ H, e.card = 3)
    (hk : K ⊆ replaceTwo H a b f j) (_ha : f ∈ K) (_hb : j ∈ K)
    {P : Finset (Occ α)} (hp : Maximizing O H P) (Q : System α → Finset (Occ α))
    (hQ : ∀ C ∈ comps K, Family O C (Q C)) :
    (∑ C ∈ comps K, amount H (Q C)) + 2 ≤ amount H P := by
  obtain ⟨re,he⟩ := join_families (hk.trans (raw_subset s)) hQ
  have ds : ∀ d ∈ (comps K).biUnion Q, Disjoint (a.2 ∪ b.2) d.2 := by
    intro d hd
    obtain ⟨C,hC,hd⟩ := mem_biUnion.mp hd
    exact (disjoint_verts_del H _).symm.mono_right
      (raw_support s r ((isClosedIn_of_mem_comps hC).1.trans hk) ((hQ C hC).1 d hd))
  obtain ⟨fb,hb⟩ := s.second.add re (fun _ h => (ds _ h).mono_left subset_union_right)
  have hd : ∀ d ∈ insert b ((comps K).biUnion Q), Disjoint a.2 d.2 := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hm
    · exact s.dis
    exact (ds d hm).mono_left subset_union_left
  obtain ⟨fa,ha⟩ := s.first.add fb hd
  have h := hp.2.2 _ fa
  rw [ha,hb,he] at h
  omega

end JSP621.Score
