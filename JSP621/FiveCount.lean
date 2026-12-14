module
public import JSP621.FiveParts

/-! If all old edges still lie within components, the upper row
connects every component. Without it there are at most two. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g

theorem held_of_split {U : System α} (kn : ∀ e ∈ K, e.Nonempty)
    (rest : ∀ e ∈ U \ K, ∃ C ∈ comps K, e ⊆ verts C) : Held U K := by
  intro e he
  by_cases ek : e ∈ K
  · obtain ⟨D,hd,ed⟩ := mem_biUnion.mp (show e ∈ (comps K).biUnion id by
      rw [biUnion_comps kn];exact ek)
    exact ⟨D,hd,fun _ h => mem_verts_of_mem ed h⟩
  exact rest e (mem_sdiff.mpr ⟨he,ek⟩)

theorem top_ports (i : ℕ) (hi : i ∈ rim) (not45 : i ∉ ({4,5} : Finset ℕ)) (g : ℕ → α) :
    fold g (g i) ∈ top g := by
  have sm : i ∈ ({0,1,2,3} : Finset ℕ) := (show rim \ {4,5} ⊆ {0,1,2,3} by decide)
    (mem_sdiff.mpr ⟨hi,not45⟩)
  simp only [top,fold,send,mem_insert,mem_singleton] at *
  rcases sm with rfl|rfl|rfl|rfl <;> split <;> simp_all

theorem model_count (a : FiveFrame N A g) (sub : K ⊆ M) (held : Held R K) :
    (comps K).card ≤ 1 + absent K (top g) := by
  have all := fun C hc => three_ports a sub held (C := C) hc
  unfold absent
  split
  · rename_i tk
    have s : comps K ⊆ hits K (top g) := by
      intro C hc
      refine mem_filter.mpr ⟨hc,?_⟩
      by_contra no
      have le : ports g C ⊆ {4,5} := by
        intro i hi
        by_contra n
        obtain ⟨ir,iv⟩ := mem_filter.mp hi
        exact no ⟨_,mem_inter.mpr ⟨iv,top_ports i ir n g⟩⟩
      have := (card_le_card le).trans card_le_two
      have := all _ hc
      omega
    exact (card_le_card s).trans (row_single tk (insert_nonempty _ _))
  have ds : (comps K : Set (System α)).PairwiseDisjoint (ports g) := by
    intro C hc D hd ne
    exact disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp
      (disjoint_verts_of_comps hc hd ne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have le := sum_le_sum (s := comps K) all
  rw [←card_biUnion ds,sum_const,smul_eq_mul] at le
  have sb : (comps K).biUnion (ports g) ⊆ rim := by
    intro i hi
    obtain ⟨C,_,ic⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp ic).1
  have := le.trans (card_le_card sb)
  rw [show rim.card = 6 by decide] at this
  omega

theorem model_rigid (a : FiveFrame N A g) (cl : ClassQ M)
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
  have cnt := model_count a sub held
  have sc : (special g K).card ≤ (comps K).card := card_le_card (filter_subset _ _)
  have left : absent K (top g) = 0 := by omega
  have right : absent K (bot g) = 0 := by omega
  have ns : (R) ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have eq : K = M := by
    unfold absent at left right
    exact Subset.antisymm sub (insert_subset (by split at left <;> first | assumption | omega)
      (insert_subset (by split at right <;> first | assumption | omega) ns))
  refine ⟨eq,connected_of_ncomp cl.1 ?_⟩
  have ne := one_le_ncomp cl.1.edges_nonempty (show (M).Nonempty from insert_nonempty _ _)
  rw [ncomp_eq_card_comps] at ne ⊢
  rw [eq] at cnt
  rw [eq] at left
  omega

end JSP621.Score.Five
