module
public import JSP621.MarkedPair

/-!
A Hall bound with two spare positions. If the sum of capacities exceeds
the number of touched old links by at least two, a subcollection can
meet all its old links and any one chosen additional incident link.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {G H K : System α} {P : Finset (System α)}

theorem spare_hall (c : System α → ℕ) (gh : G ⊆ H)
    (cap : ∀ C ∈ P, HasCapacity H C (c C))
    (bad : (P.biUnion (links G)).card + 2 ≤ ∑ C ∈ P, c C) :
    ∃ X ⊆ P, (X.biUnion (links G)).card + 2 ≤ ∑ C ∈ X, c C ∧
      ∀ e ∈ X.biUnion (links H), ∃ U : System α → Finset α,
        (∀ C ∈ X, IsTauSet C (U C)) ∧ IsTransversal (insert e (X.biUnion (links G))) (X.biUnion U) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases sm : ∃ Y ⊂ P, (Y.biUnion (links G)).card + 2 ≤ ∑ C ∈ Y, c C
    · obtain ⟨Y,hy,h⟩ := sm
      obtain ⟨X,hx,he⟩ := ih Y hy (fun C hc => cap C (hy.1 hc)) h
      exact ⟨X,hx.trans hy.1,he⟩
    push Not at sm
    refine ⟨P,Subset.refl _,bad,?_⟩
    intro e he
    let A := P.biUnion (links G)
    let D := insert e A
    have sub : D ⊆ P.biUnion (links H) := by
      apply insert_subset he
      intro f hf
      obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hf
      exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr
        ⟨sdiff_subset_sdiff gh (Subset.refl _) (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩⟩
    let N := fun f => P.filter fun C => f ∈ links H C
    have hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion N, c C := by
      intro W hw
      rcases W.eq_empty_or_nonempty with rfl|⟨f,hf⟩
      · simp
      have hs : W.biUnion N ⊆ P := by
        intro C hc
        obtain ⟨_,_,h⟩ := mem_biUnion.mp hc
        exact (mem_filter.mp h).1
      obtain ⟨C,hC,hfC⟩ := mem_biUnion.mp (sub (hw hf))
      have hn : P \ W.biUnion N ⊂ P :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hC)).2
          (mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hC,hfC⟩⟩)⟩
      have compl : (P \ W.biUnion N).biUnion (links G) ⊆ D \ W := by
        intro a ha
        obtain ⟨B,hB,hm⟩ := mem_biUnion.mp ha
        obtain ⟨hB,nb⟩ := mem_sdiff.mp hB
        refine mem_sdiff.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨B,hB,hm⟩),fun h =>
          nb (mem_biUnion.mpr ⟨a,h,mem_filter.mpr ⟨hB,?_⟩⟩)⟩
        exact mem_filter.mpr ⟨sdiff_subset_sdiff gh (Subset.refl _) (mem_filter.mp hm).1,
          (mem_filter.mp hm).2⟩
      have := card_le_card compl
      have := sum_sdiff (f := c) hs
      have := sm _ hn
      have := card_sdiff_add_card_eq_card hw
      have : D.card ≤ (P.biUnion (links G)).card + 1 := card_insert_le _ _
      omega
    obtain ⟨a,bound,mem,cover,_⟩ := hall_capacity _ _ hall
    have can : ∀ C ∈ P, ∃ U, IsTauSet C U ∧ IsTransversal (a C) U :=
      fun C hC => cap C hC (a C) (fun f hf => (mem_filter.mp (mem C f hf).2).2) (bound C)
    choose! U hU using can
    refine ⟨U,fun C hC => (hU C hC).1,?_⟩
    intro f hf
    obtain ⟨C,hC,ha⟩ := cover f hf
    have hcp := (mem_filter.mp hC).1
    obtain ⟨x,hx⟩ := (hU C hcp).2 f ha
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_biUnion.mpr ⟨C,hcp,(mem_inter.mp hx).2⟩⟩⟩

theorem swap_keep (hp : P ⊆ comps K) (hg : ∀ C ∈ P, C ⊆ G)
    {U : System α → Finset α} (hu : ∀ C ∈ P, IsTauSet C (U C))
    (hcover : IsTransversal (P.biUnion (links G)) (P.biUnion U))
    {T : Finset α} (ht : IsTauSet G T) {w : α} (hw : w ∈ T)
    (away : ∀ C ∈ P, w ∉ verts C) :
    ∃ R, IsTauSet G R ∧ P.biUnion U ⊆ R ∧ w ∈ R := by
  let V := fun C => T ∩ verts C
  have localSize : ∀ C ∈ P, (U C).card ≤ (V C).card := by
    intro C hC
    rw [(hu C hC).2]
    apply tau_le_card
    intro e he
    obtain ⟨z,hz⟩ := ht.1 e (hg C hC he)
    obtain ⟨he',hz'⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨he',mem_inter.mpr ⟨hz',mem_verts_of_mem he he'⟩⟩⟩
  have dis : (P : Set (System α)).PairwiseDisjoint V :=
    fun _ hC _ hD hcd => (disjoint_verts_of_comps (hp hC) (hp hD) hcd).mono
      inter_subset_right inter_subset_right
  have sz : (P.biUnion U).card ≤ (P.biUnion V).card := by
    rw [card_biUnion dis]
    exact card_biUnion_le.trans (sum_le_sum localSize)
  have sub : P.biUnion V ⊆ T := by
    intro z hz
    obtain ⟨C,_,h⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp h).1
  have tr : IsTransversal G ((T \ P.biUnion V) ∪ P.biUnion U) := by
    intro e he
    obtain ⟨x,hx⟩ := ht.1 e he
    obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
    by_cases hxv : x ∈ P.biUnion V
    · obtain ⟨C,hC,hxv⟩ := mem_biUnion.mp hxv
      by_cases hm : e ∈ C
      · obtain ⟨z,hz⟩ := (hu C hC).1 e hm
        exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_right _
          (mem_biUnion.mpr ⟨C,hC,(mem_inter.mp hz).2⟩)⟩⟩
      exact isTransversal_mono subset_union_right hcover e (mem_biUnion.mpr
        ⟨C,hC,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hm⟩,⟨x,mem_inter.mpr ⟨hxe,(mem_inter.mp hxv).2⟩⟩⟩⟩)
    exact ⟨x,mem_inter.mpr ⟨hxe,mem_union_left _ (mem_sdiff.mpr ⟨hxt,hxv⟩)⟩⟩
  refine ⟨_,⟨tr,le_antisymm ?_ (tau_le_card tr)⟩,subset_union_right,
    mem_union_left _ (mem_sdiff.mpr ⟨hw,?_⟩)⟩
  · apply (card_union_le _ _).trans
    have := card_sdiff_add_card_eq_card sub
    have := ht.2
    omega
  intro hm
  obtain ⟨C,hC,hv⟩ := mem_biUnion.mp hm
  exact away C hC (mem_inter.mp hv).2

end JSP621.Score
