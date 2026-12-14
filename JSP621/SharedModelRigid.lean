module
public import JSP621.SharedModelSum
public import JSP621.SharedPath

/-! The joined even ports and the lower row force a single component. All surviving score would have to use the folded point. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot model special absent row_gain special_count held_of_split Held model_sub)
section
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
theorem model_rigid (a : SharedFrame N A g) (q : Joined N A g) (cl : ClassQ M)
    (sub : K ⊆ M) (tk : tau K = tau M) (high : 2 ≤ value unitCost M)
    (hi : 6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 6 +
      6 * (((R) \ K).card : ℤ) + 3 * ((((R) \ K).card - 1 : ℕ) : ℤ))
    (tie : ((R) \ K).card = 1 → 6 * value unitCost K = 6 * ((special g K).card : ℤ) + 12 →
      ∃ C ∈ comps K, ∀ e ∈ (R) \ K, e ⊆ verts C) :
    K = M ∧ Connected M := by
  have miss := model_miss a sub
  have gain := row_gain (model_top a) (model_bot a) miss sub tk
  change value unitCost M + _ + _ + _ ≤ _ at gain
  have cap := special_count miss
  have small : ((R) \ K).card ≤ 1 := by omega
  have kn := (cl.1.mono sub).edges_nonempty
  have held : Held R K := by
    apply held_of_split kn
    intro e he
    have := card_pos.mpr ⟨_,he⟩
    obtain ⟨C,hc,home⟩ := tie (by omega) (by omega)
    exact ⟨C,hc,home e he⟩
  have bk : bot g ∈ K := by
    by_contra no
    have : absent K (bot g) = 1 := ite_eq_right no
    omega
  have cnt := a.model_count q held bk
  have left : absent K (top g) = 0 := by omega
  have ns : (R) ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have eq : K = M := by
    unfold absent at left
    exact Subset.antisymm sub (insert_subset (by split at left <;> first | assumption | omega)
      (insert_subset bk ns))
  refine ⟨eq,connected_of_ncomp cl.1 ?_⟩
  have ne := one_le_ncomp cl.1.edges_nonempty (show (M).Nonempty from insert_nonempty _ _)
  rw [ncomp_eq_card_comps] at ne ⊢
  rw [eq] at cnt
  rw [eq] at left
  have all : comps (model N A g) ⊆ special g (model N A g) := by
    intro C hc
    refine mem_filter.mpr ⟨hc,?_⟩
    by_contra no
    obtain ⟨co,dis⟩ := a.model_side (isClosedIn_of_mem_comps hc).1 no
    obtain ⟨e,he⟩ := link_exists a.co (nonempty_of_mem_comps hc) (a.model_proper co)
    obtain ⟨en,nn⟩ := a.model_link hc dis he
    exact (mem_sdiff.mp nn).2 (model_sub (mem_image_of_mem _ en))
  have := card_le_card all
  omega
variable (a : SharedFrame N A g)
include a
theorem model_final (no_intact : ∀ b, Valid M M b → score M b.1 b.2 = 2 → g 0 ∈ b.2 → False)
    (h : FirstQ H) (sn : size N ≤ size H) (cl : ClassQ M)
    (rob : Robust N) (cr : Critical M) (co : Connected M)
    (high : 2 ≤ value unitCost M) : False := by
  have sm : size M < size H := by have := size_le a;omega
  have core := h.smaller M cl sm M (Subset.refl _) cr co
  have bm : bot g ∈ M := mem_insert_of_mem (mem_insert_self _ _)
  have six : g 6 ∈ bot g := mem_insert_self _ _
  have leaf := leaf_not_compatible bm six (cl.1.1.card3 _ bm) (fun _ he xe =>
    card_le_one.mp (model_load a).1 _ (mem_filter.mpr ⟨he,xe⟩) _ (mem_filter.mpr ⟨bm,six⟩))
  obtain ⟨P,hp⟩ := exists_maximizing M M
  have large := (core P hp).1.resolve_right fun v => leaf v.2.2
  have kc : M ∈ comps M := by rw [comps_eq_singleton co cl.1];exact mem_singleton_self _
  have all : ∀ b ∈ P, g 0 ∈ b.2 := by
    intro b hb
    by_contra no
    have p := model_transfer a cl rob (Subset.refl _) kc (hp.1.1 b hb) no (hp.2.1 b hb)
    rw [sdiff_eq_empty_iff_subset.mpr model_sub] at p
    simp [positions] at p
  have one : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra ne
    exact disjoint_left.mp (hp.1.2 hb hc ne) (all b hb) (all c hc)
  have low : ∑ b ∈ P, score M b.1 b.2 ≤ ∑ _ ∈ P, 1 := by
    apply sum_le_sum
    intro b hb
    have ne : score M b.1 b.2 ≠ 2 := fun eq => no_intact b (hp.1.1 b hb) eq (all b hb)
    unfold score at ne ⊢
    omega
  rw [sum_const,smul_eq_mul,mul_one] at low
  change amount M P ≤ P.card at low
  unfold excess at large
  omega

theorem bad_of_no_intact (first : FirstQ H) (sz : size N ≤ size H) (val : value unitCost N = 3)
    (q : Joined N A g) (rob : Robust N)
    (no_intact : ClassQ M → ∀ b, Valid M M b → score M b.1 b.2 = 2 → g 0 ∈ b.2 → False) :
    ¬ ClassQ M := by
  intro cl
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have high := a.budget val cl
  obtain ⟨hi,tie⟩ := a.model_sum first sz cl a.ordinary rob hk ck
  obtain ⟨eq,co⟩ := a.model_rigid q cl hk tk high hi tie
  exact a.model_final (no_intact cl) first sz cl rob (eq ▸ ck) co high
end

end JSP621.Score.SharedFrame
