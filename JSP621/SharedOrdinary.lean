module
public import JSP621.SharedCost
public import JSP621.MarkDegree

/-! Ordinary component bounds under deletion in a two-obstruction host. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G A D C K : System α} {T : Finset α}
  {g : ℕ → α}
local notation "N" => (insert T G)
variable (h : SharedRow H G A D T g)
include h

theorem hn : ∀ e ∈ N, e.Nonempty :=
  fun e he => card_pos.mp (by rw [h.tr.linear.card3 _ he];decide)

theorem side (s : C ⊂ N) (nt : T ∉ C) (r : Critical C) (d : Connected C) :
    ∃ c, Sharp N C c := by
  have cg : C ⊆ G := fun _ he =>
    (mem_insert.mp (s.1 he)).resolve_left (fun e => nt (e ▸ he))
  have cl := h.tr.old.sub cg
  have a := cl.1
  have sm : size C < size H := by have := size_sub s.1;have := h.tr.small;omega
  have ind := h.first.smaller C cl sm
  obtain ⟨Q,hq⟩ := exists_maximizing C C
  obtain ⟨bound,eq⟩ := ind C (Subset.refl _) r d Q hq
  have ht : ∀ u ∈ Q, 3 ≤ (positions (N \ u.1) u.2).card := by
    intro u hu
    have hv := (hq.1.1 _ hu).mono s.1
    exact h.rob u ⟨hv.2.1,hv.2⟩
  have he : excess (value unitCost C) (amount C Q) = 2 →
      (∀ u ∈ Q, score C u.1 u.2 = 2) ∧ IntactPairs C Q Prod.fst Prod.snd :=
    fun hh => ⟨eq hh,weak_intact unitCost (fun _ _ => le_rfl) d a.edges_nonempty r
      (fun e he => (a.1.card3 e he).le) ((nonnegative_iff hq).mpr (by omega))
      (fun D hd => ind D hd.1) Q hq.1⟩
  obtain ⟨c,hc,hs,hl,heq⟩ := sharper (F := Prod.fst) (I := Prod.snd)
    h.tr.co h.hn h.tr.crit s d.1 r (fun u hu => (hq.1.1 u hu).2.1)
    (fun u hu => (hq.1.1 u hu).support) hq.1.2 hq.2.1 ht (value unitCost C) bound he
  refine ⟨c,hc,hs,hl,?_⟩
  intro tie
  obtain ⟨hc2,hi,hcase⟩ := heq tie
  refine ⟨hc2,?_⟩
  rintro ⟨p,hp,free⟩
  rcases hcase with ⟨v,_⟩|⟨cnt,full⟩
  · exact v
  let A : Occ α → Finset (Position α) := fun u => positions (N \ C) u.2
  have less : Q.biUnion A ⊂ incidences N C := by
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


theorem aggregate (sub : K ⊂ N) {c : System α → ℕ} (slot : ∀ C ∈ comps K, Slots N C (c C))
    (b : System α → ℤ)
    (local_bound : ∀ C ∈ comps K, 6 * value unitCost C ≤
      2 * ((incidences N C).card : ℤ) + 3 * c C + b C) :
    (∑ C ∈ comps K, c C) < (N \ K).card ∧
    6 * value unitCost K ≤ 2 * ((incidences N K).card : ℤ) +
      3 * (∑ C ∈ comps K, c C : ℕ) + ∑ C ∈ comps K, b C := by
  constructor
  · rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he,sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr sub.2)
    exact (strict_matching h.tr.co h.hn h.tr.crit _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 sub⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun _ hC => (slot _ hC).capacity)).trans_le (card_le_card (surviving_links N K))
  have hs := sum_le_sum local_bound
  have hi := positions_bound N K
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (sub.1 he)
  simp only [sum_add_distrib,←mul_sum,value_sum unitCost kn,←Nat.cast_sum] at hs
  omega

theorem charged {Q : Finset (Occ α)} (s : C ⊆ N) (hq : Family (C.erase T) C Q)
    (pos : ∀ a ∈ Q, 0 < score C a.1 a.2) :
    amount C Q + Q.card ≤ (incidences N C).card :=
  contact_budget s (fun _ ha => (hq.1 _ ha).2.1) hq.2 (fun _ ha => (hq.1 _ ha).support)
    (fun _ ha => h.rob _ ⟨(hq.1 _ ha).2.1.trans s,((hq.1 _ ha).mono s).2⟩) pos

theorem vertex_bound {v : α} (hv : v ∈ verts N) (hk : K ⊆ del N {v})
    (cost : tau K = tau (del N {v})) {err : ℤ}
    (sum : 6 * value unitCost K ≤ 2 * ((incidences N K).card : ℤ) +
      3 * ((N \ K).card : ℤ) - 3 + err) :
    3 * ((N \ K).card - 4 : ℤ) + 2 * (deg N v - 4 : ℤ) +
    12 * ((verts N \ verts K).card - 1 : ℤ) ≤ err + 1 := by
  have s := hk.trans (del_subset _ _)
  have sub := (removed_subset (singleton_subset_iff.mpr hv)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hd := sum_le_sum_of_subset (f := deg N) sub
  rw [sum_singleton] at hd
  have hl := triple_lost_budget h.tr.linear.card3 s
  have he := card_sdiff_add_card_eq_card s
  have hs := card_sdiff_add_card_eq_card (verts_mono s)
  have ht := tau_le_tau_del_add_one h.hn v
  have hp := h.tr.val
  rw [ordinary_value] at hp sum
  omega

end JSP621.Score.SharedRow
