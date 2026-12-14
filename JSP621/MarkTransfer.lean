module
public import JSP621.MarkSides
public import JSP621.MarkGain
public import JSP621.DegreeBudget

/-! Transfer across two marked demands. At each selected end there is
only one old base incidence. Together with the two exterior arm
positions, it is paid for by the corresponding new edge. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O G C : System α} {a b : Occ α}
  {f j V : Finset α} {u v x y p q : α}

theorem Valid.end_one (ha : Valid O H a) (hp : p ∈ verts a.1 \ a.2) : deg a.1 p ≤ 1 := by
  have hv := ha
  obtain ⟨_,_,k,g,hg,he,hi⟩ := hv
  rw [ha.ends he hi hg] at hp
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hp
  have hs : (a.1.filter (g i ∈ ·)) ⊆ ((base k).filter (i ∈ ·)).image (image g) := by
    rw [he]
    intro e h
    obtain ⟨he,hp⟩ := mem_filter.mp h
    obtain ⟨e,hb,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,hzg⟩ := mem_image.mp hp
    have : z = i := hg (label_mem hb hz) (mem_union_left _ hi') hzg
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hb,this ▸ hz⟩)
  exact (card_le_card hs).trans (card_image_le.trans
    ((incidence k).2.2.2.2.2.1 i hi').le)

private theorem arm_payment (d : Defect O H a f u) (hp : p ∈ verts a.1 \ a.2)
    (hc : (armEdge f u p).card = f.card) (hd : Disjoint V a.2) :
    (positions a.1 V).card + (f ∩ V).card ≤
      (positions a.1 (V.erase p)).card + (armEdge f u p ∩ V).card := by
  have np : p ∉ f.erase u := by
    intro h
    unfold armEdge at hc
    rw [insert_eq_of_mem h] at hc
    have := card_erase_lt_of_mem d.hit
    omega
  have eq : f.erase u ∩ V = f ∩ V := by
    ext z
    have : u ∉ V := fun hv => disjoint_left.mp hd hv d.inside
    simp only [mem_inter,mem_erase]
    grind
  by_cases h : p ∈ V
  · have e : armEdge f u p ∩ V = insert p (f ∩ V) := by
      rw [← eq]
      ext
      simp [armEdge,h]
    have hp' : p ∉ f ∩ V := by rw [← eq]; exact fun hm => np (mem_inter.mp hm).1
    rw [e,card_insert_of_notMem hp',incidence_degree,incidence_degree]
    have := add_sum_erase V (deg a.1) h
    have := d.valid.end_one hp
    omega
  rw [erase_eq_of_notMem h]
  apply Nat.add_le_add_left
  rw [← eq]
  exact card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _))

private theorem card_positions_union (A B : System α) (V : Finset α) :
    (positions (A ∪ B) V).card ≤ (positions A V).card + (positions B V).card := by
  have he : positions (A ∪ B) V = positions A V ∪ positions B V := by
    ext p
    simp only [positions,mem_sigma,mem_union]
    tauto
  rw [he]
  exact card_union_le _ _

theorem restore_positions (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K) (hv : V ⊆ verts K) :
    (positions H V).card ≤ (positions K V).card +
      (markPositions a b p q (exterior H a b) K V).card := by
  let G := exterior H a b
  let R := G ∩ K
  let A := armEdge f u p
  let B := armEdge j v q
  have d := (disjoint_verts_del H (a.2 ∪ b.2)).mono_left (hv.trans (mark_support r hk))
  have pa := arm_payment s.first r.endA r.cardA (d.mono_right subset_union_left)
  have pb := arm_payment s.second r.endB r.cardB (d.mono_right subset_union_right)
  have hg : G ⊆ H := del_subset _ _
  have hh : H = ((a.1 ∪ b.1) ∪ ({f,j} : System α)) ∪ ((G \ K) ∪ R) := by
    have he : (G \ K) ∪ R = G := sdiff_union_inter _ _
    rw [he,← r.removed]
    exact (sdiff_union_of_subset hg).symm
  have hle : (positions H V).card ≤
      (positions a.1 V).card + (positions b.1 V).card + ((f ∩ V).card + (j ∩ V).card) +
      ((positions (G \ K) V).card + (positions R V).card) := by
    conv_lhs => rw [hh]
    have he : (positions ({f,j} : System α) V).card = (f ∩ V).card + (j ∩ V).card := by
      rw [positions,card_sigma,sum_pair r.distinct]
    rw [← he]
    exact (card_positions_union _ _ V).trans (Nat.add_le_add
      ((card_positions_union _ _ V).trans (Nat.add_le_add_right (card_positions_union _ _ V) _))
      (card_positions_union _ _ V))
  have ke : K = insert A (insert B R) := by
    refine Subset.antisymm ?_ (insert_subset ha (insert_subset hb inter_subset_right))
    intro e he
    rcases mem_insert.mp (hk he) with eq|h
    · exact mem_insert.mpr (Or.inl eq)
    rcases mem_insert.mp h with eq|h
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl eq))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨h,he⟩))
  have kn : A ∉ insert B R := fun hm =>
    r.newA (mem_inter.mp ((mem_insert.mp hm).resolve_left r.different)).1
  have kn' : B ∉ R := fun hm => r.newB (mem_inter.mp hm).1
  have kc : (positions K V).card =
      (A ∩ V).card + ((B ∩ V).card + (positions R V).card) := by
    rw [positions,card_sigma,ke,sum_insert kn,sum_insert kn',positions,card_sigma]
  have dd := s.first.valid.disjoint_base s.second.valid s.dis h3
  have db : Disjoint (a.1 ∪ b.1) (G \ K) := by
    apply disjoint_left.mpr
    intro e he h
    have hm : e ∈ H \ exterior H a b := by rw [r.removed]; exact mem_union_left _ he
    exact (mem_sdiff.mp hm).2 (mem_sdiff.mp h).1
  have d1 : Disjoint (positions a.1 (V.erase p)) (positions b.1 (V.erase q)) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp dd (mem_sigma.mp h).1 (mem_sigma.mp h').1
  have d2 : Disjoint (positions a.1 (V.erase p) ∪ positions b.1 (V.erase q))
      (positions (G \ K) V) := by
    apply disjoint_left.mpr
    intro w hw hm
    apply disjoint_left.mp db _ (mem_sigma.mp hm).1
    rcases mem_union.mp hw with h|h
    · exact mem_union_left _ (mem_sigma.mp h).1
    exact mem_union_right _ (mem_sigma.mp h).1
  rw [markPositions,card_union_of_disjoint d2,card_union_of_disjoint d1]
  change (positions H V).card ≤ (positions K V).card + (_ + (positions (G \ K) V).card)
  unfold A B at kc
  omega

end JSP621.Score

namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O G C : System α} {a b : Occ α}
  {f j V : Finset α} {u v x y p q : α}

private theorem count_diff (h : G ⊆ H) (V : Finset α) :
    (positions (H \ G) V).card + (positions G V).card = (positions H V).card := by
  unfold positions
  rw [card_sigma,card_sigma,card_sigma,sum_sdiff h]

theorem restored_score (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K)
    (hc : C ∈ comps K) {Q : Finset (Occ α)} (hq : Family (O ∩ exterior H a b) C Q) :
    amount C Q ≤ amount H Q + (markPositions a b p q (exterior H a b) K (verts C)).card := by
  let L := markPositions a b p q (exterior H a b) K
  have sub := (isClosedIn_of_mem_comps hc).1
  have loc : ∀ d ∈ Q, score C d.1 d.2 ≤ score H d.1 d.2 + (L d.2).card := by
    intro d hd
    have hv := hq.1 d hd
    have v := hv.support.trans (verts_mono sub)
    have hpc := restore_positions s r h3 hk ha hb v
    have sc : positions K d.2 ⊆ positions C d.2 := by
      intro i hi
      obtain ⟨he,hx⟩ := mem_sigma.mp hi
      exact mem_sigma.mpr ⟨(isClosedIn_of_mem_comps hc).2 _ he
        (not_disjoint_iff.mpr ⟨i.2,(mem_inter.mp hx).1,hv.support (mem_inter.mp hx).2⟩),hx⟩
    have := card_le_card sc
    have := count_diff hv.2.1 d.2
    have sh : d.1 ⊆ H := (hv.1.trans inter_subset_right).trans (del_subset _ _)
    have := count_diff sh d.2
    unfold score L
    omega
  have hs := sum_le_sum loc
  have dis : (Q : Set (Occ α)).PairwiseDisjoint (fun d => L d.2) := by
    intro d hd e he ne
    exact disjoint_left.mpr fun _ h h' => disjoint_left.mp (hq.2 hd he ne)
      (mark_point h) (mark_point h')
  have hv : Q.biUnion (fun d => L d.2) ⊆ L (verts C) := by
    intro i hi
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hi
    exact mark_mono (hq.1 d hd).support hm
  have hn := card_le_card hv
  rw [card_biUnion dis] at hn
  rw [sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_left hn _)

theorem Defect.add (d : Defect O H a f u) {Q : Finset (Occ α)}
    (hf : Family O H Q) (hd : ∀ c ∈ Q, Disjoint a.2 c.2) :
    Family O H (insert a Q) ∧ amount H (insert a Q) = 1 + amount H Q := by
  have h : a ∉ Q := by
    intro hm
    obtain ⟨z,hz⟩ := d.valid.nonempty
    exact disjoint_left.mp (hd a hm) hz hz
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|h'
    · exact d.valid
    exact hf.1 _ h'
  · intro b hb c hc hne
    rcases mem_insert.mp hb with rfl | h'
    · rcases mem_insert.mp hc with rfl | h''
      · exact (hne rfl).elim
      exact hd c h''
    rcases mem_insert.mp hc with rfl | h''
    · exact (hd b h').symm
    exact hf.2 h' h'' hne
  unfold amount total
  rw [sum_insert h,d.one]

theorem restored_total (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    {w : Finset α → ℕ} (hpos : Nonnegative w O H) {Q : System α → Finset (Occ α)}
    (hq : ∀ C ∈ comps K, Family (O ∩ exterior H a b) C (Q C)) :
    (∑ C ∈ comps K, (amount H (Q C) : ℤ)) + 2 ≤ 2 * value w H := by
  obtain ⟨hf,_⟩ := join_families (Subset.refl K) hq
  have re : Family O H ((comps K).biUnion Q) := by
    refine ⟨?_,hf.2⟩
    intro c hc
    obtain ⟨ho,_,ht⟩ := hf.1 _ hc
    exact ⟨ho.trans inter_subset_left,(ho.trans inter_subset_right).trans (del_subset _ _),ht⟩
  have ds : ∀ d ∈ (comps K).biUnion Q, Disjoint (a.2 ∪ b.2) d.2 :=
    fun d hd => (disjoint_verts_del H _).symm.mono_right
      ((hf.1 d hd).support.trans (mark_support r hk))
  obtain ⟨fb,hb⟩ := s.second.add re (fun _ h => (ds _ h).mono_left subset_union_right)
  have hd : ∀ d ∈ insert b ((comps K).biUnion Q), Disjoint a.2 d.2 := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hm
    · exact s.dis
    exact (ds d hm).mono_left subset_union_left
  obtain ⟨fa,ha⟩ := s.first.add fb hd
  have h := hpos _ fa
  have dj : (comps K : Set (System α)).PairwiseDisjoint Q := by
    intro C hc D hd ne
    apply disjoint_left.mpr
    intro d hm hn
    obtain ⟨z,hz⟩ := ((hq _ hc).1 d hm).nonempty
    exact disjoint_left.mp (disjoint_verts_of_comps hc hd ne)
      (((hq _ hc).1 d hm).support hz) (((hq _ hd).1 d hn).support hz)
  have he : amount H ((comps K).biUnion Q) = ∑ C ∈ comps K, amount H (Q C) :=
    sum_biUnion dj
  rw [ha,hb,he] at h
  rw [← Nat.cast_sum]
  omega

end JSP621.Score
