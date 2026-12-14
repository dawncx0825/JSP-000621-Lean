module
public import JSP621.FiveModelTransfer

/-! Charging a special piece in the ordinary replacement. The sole
possible exceptional interior is the one at the identified vertex.
All other positive scores are paid from discarded incidences. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : FiveFrame N A g)
include a

theorem model_leaf (cl : ClassQ M) (cs : C ⊆ M)
    (sp : (verts C ∩ (top g ∪ bot g)).Nonempty) (no : g 0 ∉ verts C) :
    ¬ Compatible C := by
  obtain ⟨six,low⟩ := model_load a
  have leaf : ∀ x ∈ verts C, deg C x ≤ 1 → ¬ Compatible C := by
    intro x hx hx'
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact leaf_not_compatible he xe (cl.1.1.card3 _ (cs he)) fun _ hc xc =>
      card_le_one.mp hx' _ (mem_filter.mpr ⟨hc,xc⟩) _ (mem_filter.mpr ⟨he,xe⟩)
  by_cases bc : bot g ∈ C
  · exact leaf _ (mem_verts_of_mem bc (mem_insert_self _ _)) ((E757.deg_mono cs _).trans six)
  have old : C ⊆ R := by
    intro e he
    have m := cs he
    simp only [model,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact (no (mem_verts_of_mem he (mem_insert_self _ _))).elim
    · exact (bc he).elim
    exact m
  obtain ⟨x,hx⟩ := sp
  obtain ⟨xc,xt⟩ := mem_inter.mp hx
  exact leaf _ xc ((E757.deg_mono old _).trans
    (model_low a (low x xt).1 (fun eq => no (eq ▸ xc))))

theorem model_charge (h : FirstQ H) (sn : size N ≤ size H)
    (cl : ClassQ M) (rob : Robust N) (sub : K ⊆ M) (kc : C ∈ comps K)
    (cr : Critical C) (sp : (verts C ∩ (top g ∪ bot g)).Nonempty) :
    6 * value unitCost C ≤ 2 * ((positions (R \ K) (verts C)).card : ℤ) +
      (if g 0 ∈ verts C then 12 else 6) := by
  have cs := (isClosedIn_of_mem_comps kc).1.trans sub
  have sm : size C < size H := (size_sub cs).trans_lt (by have := size_le a; omega)
  have core := h.smaller C (cl.sub cs) sm C (Subset.refl _) cr
    (component_connected (cl.1.mono sub).edges_nonempty kc)
  obtain ⟨P,hp⟩ := exists_maximizing C C
  let U := P.filter fun b => g 0 ∉ b.2
  let Z := P \ U
  have wz : ∀ b ∈ Z, g 0 ∈ b.2 := by
    intro b hb
    obtain ⟨hb,ne⟩ := mem_sdiff.mp hb
    exact not_not.mp fun no => ne (mem_filter.mpr ⟨hb,no⟩)
  have one : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra ne
    exact disjoint_left.mp (hp.1.2 (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 ne) (wz b hb) (wz c hc)
  let F := fun b : Occ α => positions (R \ K) b.2
  have pay : ∀ b ∈ U, score C b.1 b.2 + 1 ≤ (F b).card := by
    intro b hb
    obtain ⟨hb,no⟩ := mem_filter.mp hb
    exact model_transfer a cl rob sub kc (hp.1.1 b hb) no (hp.2.1 b hb)
  have dis : (U : Set (Occ α)).PairwiseDisjoint Prod.snd := fun _ hb _ hc =>
    hp.1.2 (mem_filter.mp hb).1 (mem_filter.mp hc).1
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ←card_biUnion (disjoint_positions (R \ K) dis)] at agg
  have bound : amount C U + U.card ≤ (positions (R \ K) (verts C)).card := by
    refine agg.trans (card_le_card ?_)
    intro p hp'
    obtain ⟨b,hb,pm⟩ := mem_biUnion.mp hp'
    exact positions_subset _ (hp.1.1 b (mem_filter.mp hb).1).support pm
  have add : amount C Z + amount C U = amount C P := sum_sdiff (filter_subset _ _)
  have : amount C U ≤ 2 * U.card := total_le_twice C U Prod.fst Prod.snd
  have : amount C Z ≤ 2 * Z.card := total_le_twice C Z Prod.fst Prod.snd
  have alt := (core P hp).1
  unfold excess at alt
  split
  · rcases alt with alt | ⟨alt,-⟩ <;> omega
  rename_i no
  have eq : Z = ∅ := eq_empty_of_forall_notMem fun b hb =>
    no ((hp.1.1 b (mem_sdiff.mp hb).1).support (wz b hb))
  have := card_eq_zero.mpr eq
  have := alt.resolve_right fun t => model_leaf a cl cs sp no t.2.2
  omega

end JSP621.Score.Five
