module
public import JSP621.GridPiece

/-! Summing the piece bounds. Ordinary pieces without low letters can
see only dropped triples and the missing non-leaf contacts. -/
@[expose] public section
namespace JSP621.Score.GridData
open E757 PA757 Finset Packing Five
variable {α : Type*} [DecidableEq α] {H N B C K : System α}
  {F P T V : Finset α}
local notation "M" => insert P (insert T B)
local notation "S" => sides B K F
local notation "U" => missing K P T

theorem charges (kn : ∀ e ∈ K, e.Nonempty) (e : Finset α) :
    ((comps K).filter (e ∈ ·)).card + absent K e ≤ 1 := by
  unfold absent
  split
  · rw [add_zero]
    refine card_le_one.mpr ?_
    intro C h D k
    obtain ⟨hc,ec⟩ := mem_filter.mp h
    obtain ⟨hd,ed⟩ := mem_filter.mp k
    by_contra ne
    exact disjoint_left.mp (disjoint_of_comps kn hc hd ne) ec ed
  rename_i ne
  have eq : (comps K).filter (e ∈ ·) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => ne ((isClosedIn_of_mem_comps
      (mem_filter.mp h).1).1 (mem_filter.mp h).2)
  rw [eq,card_empty]

variable (d : GridData H N B F P T V)
include d

theorem no_contact (hc : C ∈ S) {x : α} (hx : x ∈ verts C)
    (xp : x ∈ P ∪ T) : x ∈ U \ F := by
  obtain ⟨hc,cb,ds⟩ := mem_filter.mp hc
  have closed := (isClosedIn_of_mem_comps hc).2
  refine mem_sdiff.mpr ⟨?_,disjoint_left.mp ds hx⟩
  unfold missing
  rcases mem_union.mp xp with h|h
  · have ne : P ∉ K := fun k => d.pair_out (cb (closed _ k (not_disjoint_iff.mpr ⟨x,h,hx⟩)))
    simp [ne,h]
  have ne : T ∉ K := fun k => d.triple_out (cb (closed _ k (not_disjoint_iff.mpr ⟨x,h,hx⟩)))
  simp [ne,h]

theorem miss_bound (K : System α) :
    (missing K P T \ F).card ≤ absent K P + 2 * absent K T ∧
      (missing K P T ∩ F).card ≤ absent K P + absent K T := by
  have p := card_sdiff_add_card_inter P F
  have t := card_sdiff_add_card_inter T F
  rw [d.left,d.two] at p
  rw [d.right,d.three] at t
  have diff : ((P ∪ T) \ F).card ≤ 3 := by
    rw [union_sdiff_distrib]
    exact (card_union_le _ _).trans (by rw [d.left,d.right])
  have inter : ((P ∪ T) ∩ F).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  unfold missing absent
  split_ifs <;> simp [d.left,d.right] <;> omega

theorem side_slots (hk : K ⊆ M) (c : System α → ℕ)
    (slots : ∀ C ∈ S, Slots N C (c C)) :
    (∑ C ∈ S, c C) ≤ 2 * (absent K P + 2 * absent K T) + (B \ K).card := by
  rcases (S).eq_empty_or_nonempty with eq|ne
  · rw [eq,sum_empty];exact Nat.zero_le _
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [d.lin.card3 _ he];decide)
  have ss : S ⊆ comps K := filter_subset _ _
  have strict := strict_matching d.co hn d.cr _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (ss hc),lt_of_le_of_lt (mem_filter.mp hc).2.1 d.bs⟩)
    (fun _ hc _ hb => disjoint_verts_of_comps (ss hc) (ss hb))
    (fun _ hc => (slots _ hc).capacity)
  have sub : (S).biUnion (links N) ⊆
      (positions (N \ B) (U \ F)).image Sigma.fst ∪ (B \ K) := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨en,nk⟩ := mem_sdiff.mp (surviving_links N K (mem_biUnion.mpr ⟨C,ss hc,ec⟩))
    by_cases eb : e ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨eb,nk⟩)
    obtain ⟨x,hx⟩ := (mem_filter.mp ec).2
    obtain ⟨xe,xc⟩ := mem_inter.mp hx
    have pt : x ∈ P ∪ T := by
      have rest := d.restore x (verts_mono ((isClosedIn_of_mem_comps (ss hc)).1.trans hk) xc)
        (disjoint_left.mp (mem_filter.mp hc).2.2 xc)
      have pos := one_le_deg (mem_verts_of_mem (mem_sdiff.mpr ⟨en,eb⟩) xe)
      split at rest <;> first | assumption | omega
    exact mem_union_left _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨en,eb⟩,
      mem_inter.mpr ⟨xe,d.no_contact hc xc pt⟩⟩,rfl⟩)
  have pts : (positions (N \ B) (U \ F)).card ≤ 2 * (absent K P + 2 * absent K T) := by
    have um : U ⊆ P ∪ T := by unfold missing;split_ifs <;> simp
    have mm : P ∪ T ⊆ verts M := by rw [verts_insert,verts_insert];gcongr;exact subset_union_left
    rw [incidence_degree]
    have kn : ∑ x ∈ U \ F, deg (N \ B) x ≤ ∑ _x ∈ U \ F, 2 := by
      refine sum_le_sum fun x hx => ?_
      rw [d.restore x (mm (um (mem_sdiff.mp hx).1)) (mem_sdiff.mp hx).2,ite_eq_left
        (um (mem_sdiff.mp hx).1)]
    rw [sum_const,smul_eq_mul,mul_comm] at kn
    exact kn.trans (Nat.mul_le_mul_left _ (d.miss_bound K).1)
  exact strict.le.trans (((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_image_le.trans pts) _))

theorem upper (hk : K ⊆ M) (ck : Critical K) :
    6 * value unitCost K + 8 * (((comps K).filter fun C => P ∈ C ∧ T ∈ C).card : ℤ) ≤
      38 + 9 * ((B \ K).card : ℤ) - 4 * absent K P + 8 * absent K T := by
  have kn := fun e (h : e ∈ K) => d.nonempty e (hk h)
  choose! c data using fun C (hc : C ∈ comps K) => d.piece hk ck hc
  have side := d.side_slots hk c (fun _ h => (data _ (mem_filter.mp h).1).1 h)
  have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2)
  have fil : (comps K).filter (· ∈ S) = S := by
    ext C
    rw [mem_filter,and_iff_right_of_imp (show C ∈ S → C ∈ comps K from fun h => (mem_filter.mp h).1)]
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
    ← sum_filter,sum_const,nsmul_eq_mul,fil] at agg
  have cap := d.bill_total K
  have dis : (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ (U ∩ F)) := fun _ h _ k ne =>
    (disjoint_verts_of_comps h k ne).mono inter_subset_left inter_subset_left
  have low : ∑ C ∈ comps K, (verts C ∩ (U ∩ F)).card ≤ absent K P + absent K T := by
    rw [← card_biUnion dis]
    exact (card_le_card (biUnion_subset_iff_forall_subset.mpr
      (fun _ _ => inter_subset_right))).trans (d.miss_bound K).2
  have := charges kn P
  have := charges kn T
  have aux := agg.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr side) (by decide)))
  omega

theorem split :
    Critical M ∧ ∀ C ∈ comps M, P ∈ C → T ∉ C := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical d.nonempty
  have lo := d.lo
  have hi := d.upper hk ck
  have rem := card_sdiff_add_card_eq_card hk
  have nb : P ∉ insert T B := fun h => (mem_insert.mp h).elim d.different d.pair_out
  rw [absent_insert nb,absent_insert d.triple_out] at rem
  have gain : 6 + 2 * ((B \ K).card : ℤ) + 2 * absent K P + 2 * absent K T ≤
      value unitCost K := by
    have := card_le_card (verts_mono hk)
    rw [ordinary_value] at lo ⊢
    omega
  have eq := eq_of_subset_of_card_le hk (by omega)
  have no : ((comps K).filter fun C => P ∈ C ∧ T ∈ C).card = 0 := by omega
  subst K
  refine ⟨ck,fun C hc pc tc => ?_⟩
  exact notMem_empty C ((card_eq_zero.mp no) ▸ mem_filter.mpr ⟨hc,pc,tc⟩)
end JSP621.Score.GridData
