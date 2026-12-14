module
public import JSP621.LeafTransfer

/-!
Position and slot accounting for the components of a leaf substitution.
Each component uses only positions in its own share of the old exterior.
The special components use their numerical core directly. For the other
components strict matching saves a unit in the total slot count.
-/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H K C : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ}

def share (H K : System α) (g : ℕ → α) (C : System α) : Finset (Position α) :=
  positions (H \ K) (verts C ∩ (verts H \ inside g))

theorem base_budget (H : System α) (k : Fin 3) (hg : Set.InjOn g ↑(ends ∪ interior)) :
    (positions (edges k g) (verts H \ inside g)).card ≤ 2 := by
  unfold positions edges
  rw [card_sigma,sum_image (labels_inj hg k),← (edge_table k).2]
  apply sum_le_sum
  intro e _
  refine le_trans (card_le_card ?_) (card_image_le (f := g) (s := e \ interior))
  intro x hx
  obtain ⟨hme,hx⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hme
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun h =>
    (mem_sdiff.mp hx).2 (mem_image_of_mem _ h)⟩)

theorem total_share (ha : InA H) (K : System α) (k : Fin 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) :
    ∑ C ∈ comps K, (share H K g C).card ≤ 2 + 3 * ((H \ edges k g) \ K).card := by
  let J := (H \ edges k g) \ K
  let V := verts H \ inside g
  have hd : (comps K : Set (System α)).PairwiseDisjoint (share H K g) :=
    disjoint_positions (H \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ (verts H \ inside g)) from fun _ hc _ hd hne =>
        (disjoint_verts_of_comps hc hd hne).mono inter_subset_left inter_subset_left)
  have hj : (positions J V).card ≤ 3 * J.card := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ V).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e hm => (card_le_card inter_subset_left).trans
        (ha.1.card3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1).le
    simpa [mul_comm] using h
  have hs : (comps K).biUnion (share H K g) ⊆ positions (edges k g) V ∪ positions J V := by
    intro p hp
    obtain ⟨C,_,hm⟩ := mem_biUnion.mp hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have h' : p.2 ∈ p.1 ∩ V := inter_subset_inter (Subset.refl _) inter_subset_right hx
    by_cases hb : p.1 ∈ edges k g
    · exact mem_union_left _ (mem_sigma.mpr ⟨hb,h'⟩)
    exact mem_union_right _ (mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hb⟩,hn⟩,h'⟩)
  rw [← card_biUnion hd]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (base_budget H k hg) hj)

theorem special_score (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (hk : K ⊆ swap (del H (inside g)) f l (g i) (g j) t)
    (hC : C ∈ comps K) {O : System α} {P : Finset (Occ α)} (hp : Family O C P) :
    amount C P ≤ (share H K g C).card := by
  have hc := (isClosedIn_of_mem_comps hC).1.trans hk
  have tr := fun a ha => transfer_occ ar hb d hc (hp.1 a ha)
  have hzero := hz P ⟨fun a ha => (tr a ha).1,hp.2⟩
  obtain ⟨D,hdis,hD⟩ := charges (F := Prod.fst) (show C ⊆ H ∪ C from subset_union_right)
    (fun a ha => (hp.1 a ha).2.1) hp.2
  have he : amount (H ∪ C) P + (P.biUnion D).card = amount C P := by
    unfold amount total
    rw [card_biUnion hdis, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (hD a ha).2
  have hs : P.biUnion D ⊆ share H K g C := by
    intro p hm
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hm
    obtain ⟨he,hz⟩ := mem_sigma.mp ((hD a ha).1 hpa)
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have hy := (hp.1 a ha).support (mem_inter.mp hz).2
    have hh : p ∈ incidences H C := mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨(mem_union.mp he).resolve_right hn,hn⟩,mem_inter.mpr ⟨(mem_inter.mp hz).1,hy⟩⟩
    exact mem_sigma.mpr ⟨(mem_sigma.mp (component_positions hC hh)).1,
      mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_inter.mpr ⟨hy,(tr a ha).2 (mem_inter.mp hz).2⟩⟩⟩
  have hmono : amount (H ∪ C) P ≤ amount H P := by
    apply sum_le_sum
    intro a _
    have hle : positions (H \ a.1) a.2 ⊆ positions ((H ∪ C) \ a.1) a.2 := by
      intro p h
      obtain ⟨he,hx⟩ := mem_sigma.mp h
      obtain ⟨he,hb⟩ := mem_sdiff.mp he
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ he,hb⟩,hx⟩
    exact Nat.sub_le_sub_left (card_le_card hle) _
  have := card_le_card hs
  omega

theorem side_piece (ha : InA H) (hc : Connected H) (cr : Critical H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core unitCost H C)
    (hkn : ∀ e ∈ K, e.Nonempty) (hck : Critical K) (hC : C ∈ comps K)
    (hs : C ⊂ H) (hv : verts C ⊆ verts H \ inside g) :
    ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C ≤ (c : ℤ) + (share H K g C).card := by
  have hcc := hck.component hkn hC
  have hconn := component_connected hkn hC
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  obtain ⟨c,hslots,hle⟩ := weak_piece unitCost hc ha.edges_nonempty cr hs hconn.1
    hcc (ih C hs hcc hconn) hq (fun hnn =>
      weak_intact unitCost (fun _ _ => le_rfl) hconn (ha.mono hs.1).edges_nonempty
        hcc (fun e he => (ha.1.card3 e (hs.1 he)).le) hnn
        (fun D hd => ih D (lt_trans hd hs)) Q hq.1)
    (b := 0) (by decide) (by simp)
  have hh : Family H H Q := ⟨fun a h => (hq.1.1 a h).mono hs.1,hq.1.2⟩
  rw [hz Q hh] at hle
  have hp : incidences H C ⊆ share H K g C := by
    unfold share
    rw [inter_eq_left.mpr hv]
    exact component_positions hC
  have := card_le_card hp
  exact ⟨c,hslots,by omega⟩

theorem side_slots (ha : InA H) (hc : Connected H) (cr : Critical H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core unitCost H C)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (k : Fin 3)
    (hkn : ∀ e ∈ K, e.Nonempty) (hck : Critical K) (U : Finset (System α)) (n : ℕ)
    (hsp : ∀ C ∈ comps K, C ∈ U →
      2 * value unitCost C ≤ (n : ℤ) + (share H K g C).card)
    (hside : ∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g) :
    ∃ c : System α → ℕ, (∀ C ∈ comps K \ U, Slots H C (c C)) ∧
      (∑ C ∈ comps K \ U, c C) ≤ ((H \ edges k g) \ K).card + 1 ∧
      2 * value unitCost K ≤ (n : ℤ) * U.card + 2 +
        3 * (((H \ edges k g) \ K).card : ℤ) + (∑ C ∈ comps K \ U, c C : ℕ) := by
  let T := comps K \ U
  let J := (H \ edges k g) \ K
  let B := positions (edges k g) (verts H \ inside g)
  have aux := fun C (hC : C ∈ T) => hside C (mem_sdiff.mp hC).1 (mem_sdiff.mp hC).2
  have loc := fun C (hC : C ∈ T) => side_piece ha hc cr hz ih hkn hck
    (mem_sdiff.mp hC).1 (aux C hC).1 (aux C hC).2
  choose! c h using loc
  refine ⟨c,fun C hC => (h C hC).1,?_,?_⟩
  · rcases T.eq_empty_or_nonempty with he|he
    · change (∑ C ∈ T, c C) ≤ _
      simp [he]
    have hcap := strict_matching hc ha.edges_nonempty cr T c he
      (fun C hC => ⟨nonempty_of_mem_comps (mem_sdiff.mp hC).1,(aux C hC).1⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hn)
      (fun _ hC => (h _ hC).1.capacity)
    have hl : T.biUnion (links H) ⊆ J ∪ B.image Sigma.fst := by
      intro e he
      obtain ⟨C,hC,hm⟩ := mem_biUnion.mp he
      have hn := surviving_links H K
        (mem_biUnion.mpr ⟨C,(mem_sdiff.mp hC).1,hm⟩)
      obtain ⟨he,hn⟩ := mem_sdiff.mp hn
      by_cases hb : e ∈ edges k g
      · obtain ⟨_,x,hx⟩ := mem_filter.mp hm
        obtain ⟨hx,hy⟩ := mem_inter.mp hx
        exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,
          mem_sigma.mpr ⟨hb,mem_inter.mpr ⟨hx,(aux C hC).2 hy⟩⟩,rfl⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hb⟩,hn⟩)
    have hb : (B.image Sigma.fst).card ≤ 2 := card_image_le.trans (base_budget H k hg)
    have hu := (card_le_card hl).trans (card_union_le _ _)
    change (∑ C ∈ T, c C) ≤ J.card + 1
    exact Nat.le_of_lt_succ (hcap.trans_le (by omega))
  · have hs := sum_le_sum (s := T) (fun C hC => (h C hC).2)
    have hu := sum_le_sum (s := comps K ∩ U) (fun C hC =>
      hsp C (mem_inter.mp hC).1 (mem_inter.mp hC).2)
    have htot := add_le_add hu hs
    unfold T at htot
    rw [sum_inter_add_sum_sdiff,← mul_sum,value_sum _ hkn,sum_add_distrib,
      sum_add_distrib,add_add_add_comm _ _ _ _,sum_inter_add_sum_sdiff,
      sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum] at htot
    have hb := total_share ha K k hg
    have hn : ((comps K ∩ U).card : ℤ) * n ≤ (n : ℤ) * U.card := by
      rw [mul_comm]
      have hx : (comps K ∩ U).card ≤ U.card := card_le_card inter_subset_right
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx) (by positivity)
    omega

/-- With no information about compatibility of special components,
each of them can require at most four units of excess. -/
theorem side_sum (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : InA H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, Critical K → ∀ U : Finset (System α),
      (∀ C ∈ comps K, C ∈ U → Core unitCost M C) →
      (∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g) →
      2 * value unitCost K ≤ 3 + 4 * (((H \ edges k g) \ K).card : ℤ) + 4 * (U.card : ℤ) := by
  intro M K hk hck U hspec hside
  have hn := d.edges_nonempty (fun e he => ha.edges_nonempty e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  obtain ⟨c,_,hl,hu⟩ := side_slots ha hc cr hz ih hg k hkn hck U 4 (by
    intro C hC hm
    obtain ⟨P,hp⟩ := exists_maximizing M C
    have := special_score ar hb d hz hk hC hp.1
    rcases (hspec C hC hm P hp).1 with h|⟨h,_,_⟩
    · unfold excess at h
      omega
    omega) hside
  norm_num only at hu
  omega
end JSP621.Leaf
