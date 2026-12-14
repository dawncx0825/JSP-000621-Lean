module
public import JSP621.WeakIntact

/-!
A first-failure bound for a scored block in the weak numerical induction.
Liu §4.1 uses a full unit of slack for every piece. Here we recover one
unit globally and one per piece with a free position. In particular an
excess-three obstruction would have to satisfy all the tightness
conditions proved below.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {k : Fin 3} {g : ℕ → α}

/-- The six base edges use at most two links. The minimum number of
vertices lost by deleting the interior is seven. -/
theorem block_link_count (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (hk : K ⊆ del H (inside g)) :
    6 ≤ (H \ K).card ∧ (links H K).card + 4 ≤ (H \ K).card ∧
    (verts K).card + 7 ≤ (verts H).card := by
  let A := edges k g
  let J := (H \ K) \ A
  have hs : A ⊆ H \ K := gone hb hk
  have hsize : A.card = 6 := by
    unfold A edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hj : J.card + A.card = (H \ K).card := card_sdiff_add_card_eq_card hs
  have hp : (positions A (verts K)).card ≤ 2 := base_positions hg hk k
  have hsub : links H K ⊆ J ∪ (positions A (verts K)).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    by_cases hm : e ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨hm,hx⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  have hl := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  have hv := card_verts_eq_del (interior_support hb)
  have hv' := card_le_card (verts_mono hk)
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  omega

/-- Every extra incidence on the interior consumes one potential
external position. We count the actual residual incidence sets. -/
theorem block_position_count (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hk : K ⊆ del H (inside g)) :
    (incidences H K).card + 16 + (contacts H k g).card ≤ 3 * (H \ K).card := by
  let A := edges k g
  let J := (H \ K) \ A
  have hs : A ⊆ H \ K := gone hb hk
  have hsize : A.card = 6 := by
    unfold A edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hj : J.card + A.card = (H \ K).card := card_sdiff_add_card_eq_card hs
  have hp : (positions A (verts K)).card ≤ 2 := base_positions hg hk k
  have he : (incidences H K).card =
      (positions J (verts K)).card + (positions A (verts K)).card := by
    unfold incidences positions J
    rw [card_sigma,card_sigma,card_sigma,sum_sdiff hs]
  have hd : Disjoint (positions J (verts K)) (contacts H k g) := by
    apply disjoint_left.mpr
    intro p h1 h2
    exact disjoint_left.mp (disjoint_verts_del H (inside g))
      (verts_mono hk (mem_inter.mp (mem_sigma.mp h1).2).2)
      (mem_inter.mp (mem_sigma.mp h2).2).2
  have hsub : positions J (verts K) ∪ contacts H k g ⊆ J.sigma id := by
    intro p hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨he,hx⟩ := mem_sigma.mp h
      exact mem_sigma.mpr ⟨he,(mem_inter.mp hx).1⟩
    obtain ⟨he,hx⟩ := mem_sigma.mp h
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
    have hnk : p.1 ∉ K := fun hm =>
      disjoint_left.mp (mem_filter.mp (hk hm)).2 hxe hxi
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hnk⟩,hne⟩,hxe⟩
  have hu := card_le_card hsub
  rw [card_union_of_disjoint hd,card_sigma] at hu
  have h : ∑ e ∈ J, (id e).card ≤ ∑ _e ∈ J, 3 :=
    sum_le_sum fun e hm => h3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1
  rw [sum_const,smul_eq_mul] at h
  omega

/-- Insert a scored block back alongside chosen packings of the
surviving components, retaining its true score even when defective. -/
theorem scored_transfer {Q : System α → Finset (Occ α)}
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card ≤ 1)
    (hk : K ⊆ del H (inside g)) (hq : ∀ C ∈ comps K, Family O C (Q C)) :
    (∑ C ∈ comps K, (amount H (Q C) : ℤ)) + 2 ≤
      (amount H P : ℤ) + (contacts H k g).card := by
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
  have hscore : score H a.1 a.2 + (contacts H k g).card = 2 := by
    change 2 - (contacts H k g).card + (contacts H k g).card = 2
    omega
  have he : amount H (insert a ((comps K).biUnion Q)) =
      score H a.1 a.2 + amount H ((comps K).biUnion Q) := by
    unfold amount total
    rw [sum_insert ha]
  have := hp.2.2 _ hbig
  rw [he,hsum] at this
  rw [← Nat.cast_sum]
  omega

/-- One strict matching for the entire residual, including the case
where no component survives. -/
theorem scored_sum (w : Finset α → ℕ)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hk : K ⊂ H) (hl : (links H K).card + 4 ≤ (H \ K).card) (hm : 6 ≤ (H \ K).card)
    (r b : System α → ℕ)
    (hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2 * value w C + b C ≤ (r C : ℤ) + c + (incidences H C).card) :
    2 * value w K + (∑ C ∈ comps K, (b C : ℤ)) + 4 <
      (∑ C ∈ comps K, (r C : ℤ)) + (H \ K).card + (incidences H K).card := by
  choose! c h using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hc => (h C hc).2)
  have hn : ∀ e ∈ K, e.Nonempty := fun _ he => hne _ (hk.1 he)
  simp only [sum_add_distrib, ← mul_sum, value_sum w hn, ← Nat.cast_sum] at hsum
  have hcap : (∑ C ∈ comps K, c C) + 4 < (H \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]
      omega
    have hmatch : (∑ C ∈ comps K, c C) < (links H K).card :=
      (strict_matching hc hne crit _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 hk⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps ha hb hn)
      (fun _ hC => (h _ hC).1.capacity)).trans_le (links_bound H K)
    omega
  have := positions_bound H K
  simp only [← Nat.cast_sum]
  omega

def lost (H K : System α) : ℕ := (verts H).card - ((verts K).card + 7)

def surcharge (w : Finset α → ℕ) (H K : System α) : ℕ :=
  (∑ e ∈ H \ K, w e) - 2 * (H \ K).card

theorem scored_gain (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e) (hk : K ⊆ H)
    (hv : (verts K).card + 7 ≤ (verts H).card) (ht : tau H = tau K + 3) :
    4 * ((H \ K).card : ℤ) - 26 + 4*lost H K + 2*surcharge w H K =
      2*value w K - 2*value w H := by
  have h : ∑ _e ∈ H \ K, (2 : ℕ) ≤ ∑ e ∈ H \ K, w e :=
    sum_le_sum fun e he => hw e (mem_sdiff.mp he).1
  rw [sum_const,smul_eq_mul] at h
  have := sum_sdiff (f := w) hk
  unfold value lost surcharge
  simp only [← Nat.cast_sum]
  omega

/-- Any scored block may be removed, regardless of the maximizing
packing chosen on H. Every critical reduction of its exterior and every
choice of maximizing packings there obey this estimate. -/
theorem scored_estimate (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card ≤ 1)
    (hk : K ⊆ del H (inside g)) (hcrit : Critical K) (ht : tau K = tau (del H (inside g)))
    (Q : System α → Finset (Occ α)) (hq : ∀ C ∈ comps K, Maximizing O C (Q C))
    (b : System α → ℕ) (hb1 : ∀ C ∈ comps K, b C ≤ 1)
    (hfree : ∀ C ∈ comps K, b C = 1 → ∃ p ∈ incidences H C, ∀ a ∈ Q C, p.2 ∉ a.2) :
    excess (value w H) (amount H P) + (∑ C ∈ comps K, (b C : ℤ)) +
      4 * lost H K + 2 * surcharge w H K ≤ 3 := by
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne e (hsub.1 he)
  obtain ⟨hm,hl,hv⟩ := block_link_count hg hb hk
  have hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2*value w C + b C ≤ (amount H (Q C) : ℤ)+ c + (incidences H C).card := by
    intro C hC
    have hs : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hkn hC
    have hconn := component_connected hkn hC
    refine weak_piece w hc hne crit hs (nonempty_of_mem_comps hC) hcc
      (ih C hs hcc hconn) (hq _ hC) ?_ (hb1 _ hC) (hfree _ hC)
    intro hnn
    exact weak_intact w (fun e he => hw _ (hs.1 he)) hconn (fun e he=>hne _ (hs.1 he)) hcc
      (fun e he => h3 _ (hs.1 he)) hnn (fun D hd => ih D (lt_trans hd hs)) (Q C) (hq _ hC).1
  have hsum := scored_sum w hc hne crit hsub hl hm (fun C => amount H (Q C)) b hloc
  have hpos := block_position_count h3 hg hb hk
  have htrans := scored_transfer (Q := Q) hp hg ho hb h0 hk (fun _ hC => (hq _ hC).1)
  have hval := scored_gain w hw hsub.1 hv (by rw [ht]; exact Block.drop crit hne hg hb h0)
  unfold excess
  omega

/-- Equality leaves no spare point, removed weight, or external
position. The packing of each surviving component is arbitrary. -/
theorem scored_tie (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card ≤ 1)
    (hk : K ⊆ del H (inside g)) (hcrit : Critical K) (ht : tau K = tau (del H (inside g)))
    (Q : System α → Finset (Occ α)) (hq : ∀ C ∈ comps K, Maximizing O C (Q C))
    (he : excess (value w H) (amount H P) = 3) :
    lost H K = 0 ∧ surcharge w H K = 0 ∧
      ∀ C ∈ comps K, ∀ p ∈ incidences H C, ∃ a ∈ Q C, p.2 ∈ a.2 := by
  classical
  let b : System α → ℕ := fun C =>
    if ∃ p ∈ incidences H C, ∀ a ∈ Q C, p.2 ∉ a.2 then 1 else 0
  have h := scored_estimate w hw hc hne crit h3 ih hp hg ho hb h0 hk hcrit ht Q hq b
    (by intro _ _; unfold b; split <;> decide) (by intro C hC; simp [b])
  rw [← Nat.cast_sum] at h
  refine ⟨by omega,by omega,?_⟩
  intro C hC p hmem
  by_contra! hn
  have h1 : b C = 1 := ite_eq_left ⟨p,hmem,hn⟩
  have hl : b C ≤ ∑ C ∈ comps K, b C := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) hC
  omega

/-- Having any positive block suffices for the numerical bound. -/
theorem scored_bound (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P) (hn : P.Nonempty) :
    excess (value w H) (amount H P) ≤ 3 := by
  classical
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := hp.1.1 a ha
  rw [hE] at ho hb
  have hscore := hp.2.1 _ ha
  rw [hE,hI] at hscore
  change 0 < 2 - (contacts H k g).card at hscore
  have h0 : (contacts H k g).card ≤ 1 := by omega
  obtain ⟨K,hk,ht,hcrit⟩ := reduce_critical (H := del H (inside g))
    (fun e he => hne _ ((del_subset _ _) he))
  choose Q hQ using fun C : System α => exists_maximizing O C
  have h := scored_estimate w hw hc hne crit h3 ih hp hg ho hb h0 hk hcrit ht Q
    (fun C _ => hQ C) (fun _ => 0) (by simp) (by simp)
  rw [← Nat.cast_sum] at h
  omega

/-- Even score rules out the tie. In particular every maximizing family
at excess three contains a defective block. -/
theorem scored_tie_defective {P : Finset (Occ α)} {w : Finset α → ℕ}
    (hp : Maximizing O H P) (he : excess (value w H) (amount H P) = 3) :
    ∃ a ∈ P, score H a.1 a.2 = 1 := by
  by_contra! hn
  have h : amount H P = ∑ _a ∈ P, 2 := by
    unfold amount total
    apply sum_congr rfl
    intro a ha
    have hne := hn a ha
    have hpos := hp.2.1 a ha
    unfold score at hne hpos ⊢
    omega
  rw [sum_const,smul_eq_mul] at h
  unfold excess at he
  omega

/-- At nonnegative excess the exterior of a defective block, just as
that of an intact block, has a minimum through any exterior vertex. -/
theorem scored_exterior_available (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card ≤ 1)
    (x : α) (hx : x ∈ verts H \ inside g) : Available (del H (inside g)) x := by
  classical
  by_contra hbad
  let R := del H (inside g)
  have hn : ∀ e ∈ R, e.Nonempty := fun e he => hne e ((del_subset H _) he)
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hbad ⟨T,hT,hm⟩)
  obtain ⟨K,hk,heq,hcrit⟩ := reduce_critical (H := del R {x})
    (fun e he => hn _ ((del_subset R _) he))
  have hs := hk.trans (del_subset R {x})
  obtain ⟨P,hp⟩ := exists_maximizing O H
  choose Q hQ using fun C : System α => exists_maximizing O C
  have h := scored_estimate w hw hc hne crit h3 ih hp hg ho hb h0 hs hcrit (heq.trans ht) Q
    (fun C _ => hQ C) (fun _ => 0) (by simp) (by simp)
  rw [← Nat.cast_sum] at h
  have hnn := (nonnegative_iff hp).mp hpos
  have hsub := insert_subset (mem_sdiff.mp hx).1 (interior_support hb)
  have h8 : (insert x (inside g)).card = 8 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have he : del R {x} = del H (insert x (inside g)) := by
    ext e
    simp [R,del,and_comm,and_left_comm]
  rw [he] at hk
  have := card_le_card (verts_mono hk)
  have := card_verts_eq_del hsub
  unfold lost at h
  omega

end JSP621.Score
