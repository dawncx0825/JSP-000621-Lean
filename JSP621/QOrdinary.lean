module
public import JSP621.QLinks

/-! The strict matching estimate after reserving the merged component. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H C K : System α} {g : ℕ → α}
  {W T : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)
variable (d : QFold N A g W z)
include d

theorem contacts (s : K ⊆ M) :
    (∑ C ∈ comps K, (verts C ∩ V).card) ≤ 4 ∧
    (∑ C ∈ comps K, (incidences M C).card) ≤ 3 * (M \ K).card := by
  constructor
  · have sep : (comps K : Set (System α)).PairwiseDisjoint (fun C => verts C ∩ V) :=
      fun _ hc _ hd ne => (disjoint_verts_of_comps hc hd ne).mono
        inter_subset_left inter_subset_left
    have sub : (comps K).biUnion (fun C => verts C ∩ V) ⊆ insert z (U \ W) := by
      intro x hx
      obtain ⟨C,hc,hx⟩ := mem_biUnion.mp hx
      obtain ⟨xc,xv⟩ := mem_inter.mp hx
      obtain ⟨e,he,xe⟩ := in_verts_iff.mp xc
      exact mem_insert.mpr (d.support (s ((isClosedIn_of_mem_comps hc).1 he)) xe xv)
    have le := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_biUnion sep,card_sdiff_of_subset d.rim,d.rim_size,d.three] at le
    exact le
  refine (positions_bound M K).trans ?_
  rw [incidences,positions,card_sigma]
  have sm : ∑ e ∈ M \ K, (e ∩ verts K).card ≤ ∑ _e ∈ M \ K, 3 :=
    sum_le_sum (fun _ he => (card_le_card inter_subset_left).trans
      (d.triple (mem_sdiff.mp he).1).le)
  simpa [mul_comm] using sm

theorem ordinary_total (h : FirstQ H) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N + 5 ≤ size H) (sr : ClassQ R)
    (s : K ⊆ M) (ck : Critical K) (P : Finset (System α)) (u : P ⊆ comps K)
    (no : ∀ C ∈ P, z ∉ verts C) :
    ∃ n : ℕ, 6 * (∑ C ∈ P, value unitCost C) ≤
        2 * ((∑ C ∈ P, (incidences M C).card : ℕ) : ℤ) + 3 * (((M \ K).card - 1 : ℕ) : ℤ) + 6*n ∧
      n ≤ (∑ C ∈ P, (verts C ∩ V).card) ∧
      4*n ≤ (∑ C ∈ P, (incidences M C).card) + 2 * (∑ C ∈ P, (verts C ∩ V).card) ∧
      ((M \ K).card < 2 → 2*n ≤ (∑ C ∈ P, (verts C ∩ V).card)) ∧
      ((M \ K).card = 0 → 3*n ≤ (∑ C ∈ P, (verts C ∩ V).card)) := by
  let L := P.filter fun C => 0 < (verts C ∩ V).card
  have sub : L ⊆ P := filter_subset _ _
  have out : ∀ C ∈ P \ L, Disjoint (verts C) V := by
    intro C hc
    obtain ⟨a,b⟩ := mem_sdiff.mp hc
    exact disjoint_left.mpr fun x hx hv => b (mem_filter.mpr
      ⟨a,card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hv⟩⟩⟩)
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.ne _ (s he)
  have piece : ∀ C ∈ P, ∃ k : ℕ, (C ∈ P \ L → Slots N C k) ∧ (C ∈ L → k = 2) ∧
      6 * value unitCost C ≤ 2 * ((incidences M C).card : ℤ) + 3*k := by
    intro C cp
    have l := (isClosedIn_of_mem_comps (u cp)).1.trans s
    have cc := ck.component kn (u cp)
    have cd := component_connected kn (u cp)
    by_cases arm : C ∈ L
    · exact ⟨2,fun h' => ((mem_sdiff.mp h').2 arm).elim,fun _ => rfl,
        d.arm_charge h sn sr rob l cc cd (no _ cp) (card_pos.mp (mem_filter.mp arm).2)⟩
    have r := d.ordinary l (no _ cp)
    obtain ⟨k,_,slots,le⟩ := exterior_charge h d.lin cr co rob (by omega) (sr.sub r)
      (lt_of_le_of_lt r d.strict) cc cd
    unfold incidences at le
    rw [d.conserved l (r.trans d.strict.1) (out C (mem_sdiff.mpr ⟨cp,arm⟩))] at le
    exact ⟨k,fun _ => slots,fun cp => (arm cp).elim,le⟩
  choose! c hc using piece
  have cap := d.strict_links cr co s (sdiff_subset.trans u) out c
    (fun _ cp => (hc _ (mem_sdiff.mp cp).1).1 cp)
  have sumc := sum_sdiff (f := c) sub
  have eqc : (∑ C ∈ L, c C) = L.card * 2 := by
    rw [sum_congr rfl (g:=fun _ => 2) (fun _ cp => (hc _ (sub cp)).2.1 cp),sum_const,smul_eq_mul]
  rw [eqc] at sumc
  have tot := sum_le_sum (s:=P) (fun _ cp => (hc _ cp).2.2)
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at tot
  have ct := fun C (cp : C ∈ L) => d.arms_count s (u (sub cp)) (no _ (sub cp)) (mem_filter.mp cp).2
  have atMost := sum_le_sum_of_subset (f:=fun C => (verts C ∩ V).card) sub
  have inc := sum_le_sum_of_subset (f:=fun C => (incidences M C).card) sub
  refine ⟨L.card,by omega,?_,?_,?_,?_⟩
  · have le := sum_le_sum (s:=L) fun _ cp => (show 1 ≤ _ from (mem_filter.mp cp).2)
    simp only [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans atMost
  · have le := sum_le_sum (s:=L) fun _ cp => (ct _ cp).1
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at le
    rw [mul_comm 4]
    exact le.trans (Nat.add_le_add inc (Nat.mul_le_mul_left _ atMost))
  · intro small
    have le := sum_le_sum (s:=L) fun _ cp => (ct _ cp).2.1 small
    simp only [sum_const,smul_eq_mul] at le
    rw [mul_comm 2]; exact le.trans atMost
  · intro zero
    have le := sum_le_sum (s:=L) fun _ cp => (ct _ cp).2.2 zero
    simp only [sum_const,smul_eq_mul] at le
    rw [mul_comm 3]; exact le.trans atMost

end QFold
end JSP621.Score
