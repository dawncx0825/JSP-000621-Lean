module
public import JSP621.EssentialCut

/-! Section 9.1. The potential uses the entire assigned point set,
including vertices that became isolated during the separation. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N R B C K : System α}
  {V W : Finset α} {d : ℕ}

noncomputable def ambient (B : System α) (V : Finset α) : ℤ :=
  9 * (tau B : ℤ) - 2 * V.card - 2 * B.card

theorem ambient_le (v : verts B ⊆ V) : ambient B V ≤ value unitCost B := by
  have := card_le_card v
  unfold ambient
  rw [ordinary_value]
  omega

theorem exterior_charge (h : FirstQ H) (lin : IsL3 N) (cr : Critical N)
    (co : Connected N) (rob : Robust N) (sn : size N ≤ size H) (cl : ClassQ C)
    (s : C ⊂ N) (cc : Critical C) (cd : Connected C) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ Slots N C k ∧
      6 * value unitCost C ≤ 2 * ((incidences N C).card : ℤ) + 3 * k := by
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [lin.card3 _ he];decide)
  have ih : ∀ B ⊆ C, Critical B → Connected B → Core unitCost N B := by
    intro B sb cb db
    exact (ClassRestriction (sb.trans s.1)).mpr ((ClassRestriction sb).mp
      (h.smaller C cl ((size_strict s).trans_le sn) B sb cb db))
  obtain ⟨Q,hq⟩ := exists_maximizing N C
  obtain ⟨bound,eq⟩ := ih C (Subset.refl _) cc cd Q hq
  have ht : ∀ u ∈ Q, 3 ≤ (positions (N \ u.1) u.2).card :=
    fun _ hu => rob _ ((hq.1.1 _ hu).mono s.1)
  have he : excess (value unitCost C) (amount C Q) = 2 →
      (∀ u ∈ Q, score C u.1 u.2 = 2) ∧ IntactPairs C Q Prod.fst Prod.snd :=
    fun hh => ⟨eq hh,weak_intact unitCost (fun _ _ => le_rfl) cd cl.1.edges_nonempty cc
      (fun _ he => (cl.1.1.card3 _ he).le) ((nonnegative_iff hq).mpr (by omega))
      (fun D hd => ih D hd.1) Q hq.1⟩
  obtain ⟨k,hk,slots,le,_⟩ := sharper (F := Prod.fst) (I := Prod.snd)
    co hn cr s cd.1 cc (fun u hu => (hq.1.1 u hu).2.1)
    (fun u hu => (hq.1.1 u hu).support) hq.1.2 hq.2.1 ht (value unitCost C) bound he
  exact ⟨k,hk,slots,le⟩

theorem exterior_pos (lin : IsL3 N) (r : R ⊆ N) (s : K ⊆ R) :
    (incidences N K).card ≤ (incidences N R).card + 3 * (R \ K).card := by
  have le : (positions (N \ R) (verts K)).card ≤ (incidences N R).card :=
    card_le_card (positions_subset _ (verts_mono s))
  have b : (positions (R \ K) (verts K)).card ≤ 3 * (R \ K).card := by
    rw [positions,card_sigma]
    have sm : ∑ e ∈ R \ K, (e ∩ verts K).card ≤ ∑ _e ∈ R \ K, 3 :=
      sum_le_sum (fun _ he => (card_le_card inter_subset_left).trans
        (lin.card3 _ (r (mem_sdiff.mp he).1)).le)
    simpa [mul_comm] using sm
  rw [incidences,positions_add r s]
  omega

theorem exterior_links (s : K ⊆ R) :
    links N K ⊆ links N R ∪ (R \ K) := by
  intro e he
  obtain ⟨he,z,hz⟩ := mem_filter.mp he
  by_cases er : e ∈ R
  · exact mem_union_right _ (mem_sdiff.mpr ⟨er,(mem_sdiff.mp he).2⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,er⟩,
    z,inter_subset_inter (Subset.refl _) (verts_mono s) hz⟩)

theorem exterior_lower (h : FirstQ H) (lin : IsL3 N) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H) (sr : ClassQ R) (r : R ⊂ N)
    (v : verts R ⊆ V) (d4 : 4 ≤ d) (pos : (positions (N \ R) (verts R)).card + 6 ≤ 3*d)
    (lk : (links N R).card ≤ d) (eq : ambient R V + ambient B W = 2*(d:ℤ)-12) :
    -7 ≤ ambient B W := by
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [lin.card3 _ he];decide)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical sr.1.edges_nonempty
  have kn := (sr.1.mono hk).edges_nonempty
  have gain : ambient R V + 2 * (R \ K).card ≤ value unitCost K := by
    have := card_le_card ((verts_mono hk).trans v)
    have := card_sdiff_add_card_eq_card hk
    unfold ambient
    rw [ordinary_value]
    omega
  choose! c hc using fun C (hc : C ∈ comps K) =>
    exterior_charge h lin cr co rob sn (sr.sub ((isClosedIn_of_mem_comps hc).1.trans hk))
      (lt_of_le_of_lt ((isClosedIn_of_mem_comps hc).1.trans hk) r)
      (ck.component kn hc) (component_connected kn hc)
  have cap : ∑ C ∈ comps K, c C < d + (R \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|ne
    · rw [he,sum_empty]
      omega
    have strict := strict_matching co hn cr _ c ne
      (fun C hm => ⟨nonempty_of_mem_comps hm,lt_of_le_of_lt
        ((isClosedIn_of_mem_comps hm).1.trans hk) r⟩)
      (fun _ hu _ hv => disjoint_verts_of_comps hu hv)
      (fun _ hm => (hc _ hm).2.1.capacity)
    exact (strict.trans_le (links_bound N K)).trans_le
      (((card_le_card (exterior_links hk)).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right lk _))
  have sm := sum_le_sum (s := comps K) (fun _ hm => (hc _ hm).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at sm
  have hi := positions_bound N K
  have hp := exterior_pos lin r.1 hk
  change (incidences N R).card + 6 ≤ 3*d at pos
  omega

end JSP621.Score
