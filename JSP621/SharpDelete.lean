module
public import JSP621.HighExcess
public import JSP621.Exception

/-! Liu §§5.1–6. The per-piece estimate is derived on actual components
of a critical reduction. Equality detects an unprotected contact on any
piece of value above two. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H O C K : System α} {P : Finset (Occ α)}

def Robust (H : System α) : Prop :=
  ∀ a, Valid H H a → 3 ≤ (positions (H \ a.1) a.2).card

def Sharp (H C : System α) (c : ℕ) : Prop :=
  (c = 1 ∨ c = 2) ∧ Slots H C c ∧
  6 * value unitCost C ≤ 2 * ((incidences H C).card : ℤ) + 3 * c ∧
  (6 * value unitCost C = 2 * ((incidences H C).card : ℤ) + 3 * c →
    c = 2 ∧ (Free H C → value unitCost C = 2))

theorem Step.sharp (h : Step H O P) (rob : Robust H)
    (s : C ⊂ H) (r : Critical C) (d : Connected C) : ∃ c, Sharp H C c := by
  have a := h.ha.mono s.1
  obtain ⟨Q,hq⟩ := exists_maximizing O C
  obtain ⟨bound,eq⟩ := h.ih C s r d Q hq
  have ht : ∀ u ∈ Q, 3 ≤ (positions (H \ u.1) u.2).card := by
    intro u hu
    have hv := (hq.1.1 _ hu).mono s.1
    exact rob u ⟨hv.2.1,hv.2⟩
  have he : excess (value unitCost C) (amount C Q) = 2 →
      (∀ u ∈ Q, score C u.1 u.2 = 2) ∧ IntactPairs C Q Prod.fst Prod.snd :=
    fun hh => ⟨eq hh,weak_intact unitCost (fun _ _ => le_rfl) d a.edges_nonempty r
      (fun e he => (a.1.card3 e he).le) ((nonnegative_iff hq).mpr (by omega))
      (fun D hd => h.ih D (lt_trans hd s)) Q hq.1⟩
  obtain ⟨c,hc,hs,hl,heq⟩ := sharper (F := Prod.fst) (I := Prod.snd)
    h.co h.ha.edges_nonempty h.cr s d.1 r (fun u hu => (hq.1.1 u hu).2.1)
    (fun u hu => (hq.1.1 u hu).support) hq.1.2 hq.2.1 ht (value unitCost C) bound he
  refine ⟨c,hc,hs,hl,?_⟩
  intro tie
  obtain ⟨hc2,hi,hcase⟩ := heq tie
  refine ⟨hc2,?_⟩
  rintro ⟨p,hp,free⟩
  rcases hcase with ⟨v,_⟩|⟨cnt,full⟩
  · exact v
  let A : Occ α → Finset (Position α) := fun u => positions (H \ C) u.2
  have less : Q.biUnion A ⊂ incidences H C := by
    constructor
    · intro q hq'
      obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hq'
      exact positions_subset _ (hq.1.1 u hu).support hu'
    intro all
    obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp (all hp)
    have hv := hq.1.1 u hu
    exact free u ⟨hv.2.1.trans s.1,hv.2⟩ (mem_inter.mp (mem_sigma.mp hu').2).2
  have hs := card_lt_card less
  rw [card_biUnion (show (Q : Set (Occ α)).PairwiseDisjoint A from
    disjoint_positions _ hq.1.2)] at hs
  have sum : ∑ _u ∈ Q, 3 ≤ ∑ u ∈ Q, (A u).card := by
    apply sum_le_sum
    intro u hu
    have hv := ht u hu
    rw [positions_add s.1 (hq.1.1 _ hu).2.1] at hv
    have := full u hu
    unfold score at this
    unfold A
    omega
  rw [sum_const,smul_eq_mul] at sum
  omega

theorem Step.sharp_sum (h : Step H O P) (rob : Robust H)
    (s : K ⊂ H) (r : Critical K) :
    ∃ c : System α → ℕ, (∀ C ∈ comps K, Sharp H C (c C)) ∧
      (∑ C ∈ comps K, c C) < (H \ K).card ∧
      6 * value unitCost K ≤ 2 * ((incidences H K).card : ℤ) + 3 * (∑ C ∈ comps K, c C : ℕ) ∧
      (6 * value unitCost K = 2 * ((incidences H K).card : ℤ) + 3 * (∑ C ∈ comps K, c C : ℕ) →
       ∀ C ∈ comps K, c C = 2 ∧ (Free H C → value unitCost C = 2)) := by
  have hn := (h.ha.mono s.1).edges_nonempty
  choose! c hc using fun C (hm : C ∈ comps K) =>
    h.sharp rob (lt_of_le_of_lt (isClosedIn_of_mem_comps hm).1 s)
      (r.component hn hm) (component_connected hn hm)
  refine ⟨c,hc,?_,?_⟩
  · rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr s.2)
    exact (strict_matching h.co h.ha.edges_nonempty h.cr _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 s⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun _ hC => (hc _ hC).2.1.capacity)).trans_le (card_le_card (surviving_links H K))
  have hs := sum_le_sum (s := comps K) (fun C hm => (hc C hm).2.2.1)
  have hi := positions_bound H K
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost hn, ← Nat.cast_sum] at hs
  refine ⟨by omega,?_⟩
  intro eq C hm
  apply (hc C hm).2.2.2
  by_contra ne
  have lt := sum_lt_sum (s := comps K) (fun D hd => (hc D hd).2.2.1)
    ⟨C,hm,lt_of_le_of_ne (hc C hm).2.2.1 ne⟩
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost hn, ← Nat.cast_sum] at lt
  omega

theorem Step.sharp_pair (h : Step H O P) (rob : Robust H) (hi : 2 ≤ value unitCost H)
    {x y : α} (hx : x ∈ verts H) (hy : y ∈ verts H) (dx : 2 ≤ deg H x) (dy : 2 ≤ deg H y) :
    CanPrescribe H {x,y} := by
  by_cases ne : x = y
  · subst y
    obtain ⟨T,ht,hm⟩ := h.cr.available h.ha.edges_nonempty hx
    exact ⟨T,ht,by simpa using hm⟩
  by_contra neg
  have inc : Incomp H x y := fun T ht hm =>
    neg ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have ht := incomp_del_le h.ha ne inc
  have sv := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H {x,y})).edges_nonempty
  have s : K ⊂ H := lt_of_le_of_lt hk (del_ssubset sv (insert_nonempty _ _))
  obtain ⟨c,_,cap,sum,_⟩ := h.sharp_sum rob s ck
  have sub := (removed_subset sv).trans (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  have hd := sum_le_sum_of_subset (f := deg H) sub
  rw [card_pair ne] at hh
  rw [sum_pair ne] at hd
  have := lost_budget h.ha s.1
  have := card_sdiff_add_card_eq_card s.1
  have := card_sdiff_add_card_eq_card (verts_mono s.1)
  have := card_sdiff_add_card_eq_card (del_subset H {x,y})
  have := card_le_card hk
  have := common_edge_budget h.ha ne
  rw [ordinary_value] at hi sum
  omega

end JSP621.Score
