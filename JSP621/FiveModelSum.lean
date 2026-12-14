module
public import JSP621.FiveModelSide

/-! Summing ordinary-model components. Equality with exactly one
discarded old edge forces all its vertices into a single component:
otherwise the integrality of each component's potential loses the
two-thirds charge on every component. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {H N A K : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g

theorem model_cap (cl : ClassQ M) :
    (∑ C ∈ comps K, (positions (R \ K) (verts C)).card) ≤ 3 * (R \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint verts :=
    fun _ hc _ hb ne => disjoint_verts_of_comps hc hb ne
  rw [←card_biUnion (disjoint_positions (R \ K) dis)]
  have sub : (comps K).biUnion (fun C => positions (R \ K) (verts C)) ⊆
      positions (R \ K) (verts K) := by
    intro p hp
    obtain ⟨C,hc,pm⟩ := mem_biUnion.mp hp
    exact positions_subset _ (verts_mono (isClosedIn_of_mem_comps hc).1) pm
  refine (card_le_card sub).trans ?_
  rw [positions,card_sigma]
  have cnt : ∑ e ∈ R \ K, (e ∩ verts K).card ≤ ∑ _e ∈ R \ K, 3 :=
    sum_le_sum fun e he => (card_le_card inter_subset_left).trans
      (cl.1.1.card3 e (model_sub (mem_sdiff.mp he).1)).le
  simpa [mul_comm] using cnt

theorem model_sum (a : FiveFrame N A g) (h : FirstQ H) (sn : size N ≤ size H)
    (cl : ClassQ M) (_sr : ClassQ (N \ A)) (rob : Robust N) (sub : K ⊆ M)
    (ck : Critical K) :
    6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 6 + 6 * ((R \ K).card : ℤ) +
      3 * (((R \ K).card - 1 : ℕ) : ℤ) ∧
    ((R \ K).card = 1 → 6 * value unitCost K = 6 * ((special g K).card : ℤ) + 12 →
      ∃ C ∈ comps K, ∀ e ∈ R \ K, e ⊆ verts C) := by
  have kn := (cl.1.mono sub).edges_nonempty
  let P := comps K \ special g K
  have sp : special g K ⊆ comps K := filter_subset _ _
  have cp : P ⊆ comps K := sdiff_subset
  have no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty :=
    fun _ h p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨cp h,p⟩)
  have piece : ∀ C ∈ comps K, ∃ k : ℕ, (C ∈ P → Slots N C k) ∧
      (C ∈ special g K → k = 2) ∧
      6 * value unitCost C ≤ 2 * ((positions (R \ K) (verts C)).card : ℤ) +
        3 * k + (if g 0 ∈ verts C then 6 else 0) := by
    intro C hc
    by_cases sc : C ∈ special g K
    · refine ⟨2,fun h => ((mem_sdiff.mp h).2 sc).elim,fun _ => rfl,?_⟩
      have b := model_charge a h sn cl rob sub hc (ck.component kn hc) (mem_filter.mp sc).2
      by_cases hz : g 0 ∈ verts C <;> simp [hz] at b ⊢ <;> omega
    have cs := (isClosedIn_of_mem_comps hc).1.trans sub
    obtain ⟨cd,dis⟩ := model_side a cs (no C (mem_sdiff.mpr ⟨hc,sc⟩))
    obtain ⟨k,_,slots,le⟩ := exterior_charge h a.lin a.crit a.co rob sn
      (cl.sub cs) (model_proper a cd) (ck.component kn hc) (component_connected kn hc)
    refine ⟨k,fun _ => slots,fun h => (sc h).elim,?_⟩
    have := model_pos a cl hc dis
    split <;> omega
  choose! c data using piece
  have side := model_slots a cl sub P cp no c (fun _ hc => (data _ (cp hc)).1 hc)
  have total : (∑ C ∈ P, c C) + (special g K).card * 2 = ∑ C ∈ comps K, c C := by
    have eq : (∑ C ∈ special g K, c C) = (special g K).card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ special g K, c C = 2 from fun C hc =>
        (data _ (sp hc)).2.1 hc),sum_const,smul_eq_mul]
    rw [← eq]
    exact sum_sdiff sp
  have uni := at_most_one (P := comps K) (U := verts) (fun _ hc _ hb ne =>
    disjoint_verts_of_comps hc hb ne) (g 0)
  have ceil : (∑ C ∈ comps K, c C) ≤ (R \ K).card - 1 + (special g K).card * 2 :=
    total.ge.trans (Nat.add_le_add_right side _)
  constructor
  · have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2.2)
    simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
      ← sum_filter,sum_const,nsmul_eq_mul] at agg
    have cap := model_cap (K := K) cl
    omega
  intro one high
  by_contra neg
  obtain ⟨e,only⟩ := card_eq_one.mp one
  have em : e ∈ R \ K := only.symm ▸ mem_singleton_self _
  have card := cl.1.1.card3 e (model_sub (mem_sdiff.mp em).1)
  have small : ∀ C ∈ comps K, 6 * value unitCost C ≤
      3 * (c C : ℤ) + (if g 0 ∈ verts C then 6 else 0) := by
    intro C hc
    have le := (data C hc).2.2
    have fees : (positions (R \ K) (verts C)).card ≤ 2 := by
      rw [only,positions,card_sigma,sum_singleton]
      by_contra! big
      have eq := eq_of_subset_of_card_le (show e ∩ verts C ⊆ e from inter_subset_left)
        (by omega)
      refine neg ⟨C,hc,fun f hf => ?_⟩
      rw [only,mem_singleton] at hf
      rw [hf,←eq]
      exact inter_subset_right
    by_cases sc : C ∈ special g K
    · have := (data C hc).2.1 sc
      by_cases hz : g 0 ∈ verts C <;> simp [hz] at le ⊢ <;> omega
    have low := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (show C ∈ P from
      mem_sdiff.mpr ⟨hc,sc⟩)
    by_cases hz : g 0 ∈ verts C <;> simp [hz] at le ⊢ <;> omega
  have agg := sum_le_sum small
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
    ← sum_filter,sum_const,nsmul_eq_mul] at agg
  omega

end JSP621.Score.Five
