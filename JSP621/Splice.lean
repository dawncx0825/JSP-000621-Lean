module

public import JSP621.Insertion
public import JSP621.Rank

/-! A rank criterion for ordinary insertion. This argument works with arbitrary
finite systems. It does not assume that an exterior is induced by real APs. -/
@[expose] public section
namespace JSP621.Exterior
open E757 PA757 Finset

variable {α : Type*} [DecidableEq α] {B H : System α} {U T I P : Finset α}

theorem sparse_insert (hs : Sparse B) (hr : 3 ≤ rank B T) :
    Sparse (insert T B) := by
  intro S hS
  by_cases ht : T ⊆ S
  · let J := B.filter (· ⊆ S)
    have hj : J ⊆ B := filter_subset _ _
    have hu : support J ∪ T ⊆ S := union_subset
      (biUnion_subset_iff_forall_subset.mpr fun _ h => (mem_filter.mp h).2) ht
    have hx := hr.trans (rank_le hj T)
    have hv := card_le_card hu
    have hsub : (insert T B).filter (· ⊆ S) ⊆ insert T J := by
      intro e he
      obtain ⟨he,he'⟩ := mem_filter.mp he
      rcases mem_insert.mp he with rfl|he
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_filter.mpr ⟨he,he'⟩)
    have hm := (card_le_card hsub).trans (card_insert_le _ _)
    unfold weight at hx
    omega
  · have sub : (insert T B).filter (· ⊆ S) ⊆ B.filter (· ⊆ S) := by
      intro e he
      obtain ⟨he,he'⟩ := mem_filter.mp he
      rcases mem_insert.mp he with rfl|he
      · contradiction
      exact mem_filter.mpr ⟨he,he'⟩
    exact le_trans (Nat.add_le_add_right (card_le_card sub) _) (hs S hS)

theorem rank_pair (ha : InA B) (hs : Sparse B) (h : P.card = 2) :
    rank B P = 2 := by
  obtain ⟨J,hj,he⟩ := rank_attained B P
  have := rank_card B P
  rcases J.eq_empty_or_nonempty with rfl|hn
  · simp [weight, support, h] at he
    exact he
  have low := sparse_count (ha.mono hj) (sparse_subset hs hj) hn
  have high := card_le_card (show support J ⊆ support J ∪ P from subset_union_left)
  change J.card + 2 ≤ (support J).card at low
  unfold weight at he
  omega

/-- Any preassigned pair extends to a sparsity-preserving triple if
the full pool has rank at least three. -/
theorem extend_pair (ha : InA B) (hs : Sparse B) (hr : 3 ≤ rank B U)
    (hp : P ⊆ U) (h : P.card = 2) :
    ∃ x ∈ U \ P, 3 ≤ rank B (insert x P) ∧ Sparse (insert (insert x P) B) := by
  have p := rank_pair ha hs h
  by_contra! neg
  have all : ∀ x ∈ U, rank B (insert x P) ≤ 2 := by
    intro x hx
    by_cases hx' : x ∈ P
    · rw [insert_eq_of_mem hx',p]
    by_contra! lt
    have h3 : 3 ≤ rank B (insert x P) := by omega
    exact neg _ (mem_sdiff.mpr ⟨hx,hx'⟩) h3 (sparse_insert hs h3)
  have aux : ∀ V ⊆ U, rank B (V ∪ P) ≤ 2 := by
    intro V
    induction V using Finset.induction_on with
    | empty => simp [p]
    | @insert x V _ ih =>
      intro sub
      have hx := all x (sub (mem_insert_self _ _))
      have hl := ih (Subset.trans (subset_insert x V) sub)
      have hi := rank_mono B (show P ⊆ (V ∪ P) ∩ insert x P from
        subset_inter subset_union_right (subset_insert _ _))
      have hc := rank_submod B (V ∪ P) (insert x P)
      have he : (V ∪ P) ∪ insert x P = insert x V ∪ P := by
        ext y
        simp only [mem_union,mem_insert]
        tauto
      rw [he] at hc
      omega
  have hn := aux U (Subset.refl _)
  rw [union_eq_left.mpr hp] at hn
  omega

/-- Charge the removed edges against the seven erased vertices.
The boundary U must include every exterior incidence of a lost edge. -/
theorem boundary_rank (ha : InA H) (hs : Sparse H)
    (cnt : I.card < (H \ del H I).card)
    (hu : ∀ e ∈ H \ del H I, e ⊆ I ∪ U) :
    3 ≤ rank (del H I) U := by
  let D := H \ del H I
  obtain ⟨J,hj,he⟩ := rank_attained (del H I) U
  have hD : D ⊆ H := sdiff_subset
  have dj : Disjoint D J := disjoint_sdiff_self_left.mono_right hj
  have un : D ∪ J ⊆ H := union_subset hD (hj.trans (del_subset H I))
  have nv : (D ∪ J).Nonempty := (card_pos.mp (show 0 < D.card from
    lt_of_le_of_lt (Nat.zero_le _) cnt)).mono subset_union_left
  have lo := sparse_count (ha.mono un) (sparse_subset hs un) nv
  rw [card_union_of_disjoint dj] at lo
  have sub : verts (D ∪ J) ⊆ I ∪ (support J ∪ U) := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp he with hd|hj
    · rcases mem_union.mp (hu e hd hx) with hi|hu
      · exact mem_union_left _ hi
      exact mem_union_right _ (mem_union_right _ hu)
    exact mem_union_right _ (mem_union_left _ (mem_verts_of_mem hj hx))
  have hi := (card_le_card sub).trans (card_union_le _ _)
  change I.card < D.card at cnt
  unfold weight at he
  omega

end JSP621.Exterior

namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {U P I : Finset α}

/-- When enough edges disappear and the whole boundary is unavailable,
a designated pair always admits a sparse extension. It must create
a repeated pair or complete one of the two forbidden configurations. -/
theorem LeastQ.blocked_extension (h : LeastQ H) (hi : I ⊆ verts H) (h7 : I.card = 7)
    (drop : tau H ≤ tau (del H I) + 4) (cnt : I.card < (H \ del H I).card)
    (ext : U ⊆ verts H \ I) (hu : ∀ e ∈ H \ del H I, e ⊆ I ∪ U)
    (un : ∀ x ∈ U, ¬ Available (del H I) x)
    (hp : P ⊆ U) (h2 : P.card = 2) :
    ∃ T ⊆ U, P ⊆ T ∧ T.card = 3 ∧ Sparse (insert T (del H I)) ∧
      ((∃ e ∈ del H I, 2 ≤ (e ∩ T).card) ∨ ¬ F7Free (insert T (del H I)) ∨
        ¬ QFree (insert T (del H I))) := by
  have a := h.1.sub (del_subset H I)
  have r := Exterior.boundary_rank h.1.1 h.1.2.1 cnt hu
  obtain ⟨x,hx,_,hs⟩ := Exterior.extend_pair a.1 a.2.1 r hp h2
  have hT := insert_subset (mem_sdiff.mp hx).1 hp
  have c : (insert x P).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,h2]
  refine ⟨_,hT,subset_insert _ _,c,hs,?_⟩
  by_contra! neg
  apply h.no_insertion hi h7 drop (hT.trans ext) (fun y hy => un y (hT hy))
  refine ⟨⟨⟨?_,?_⟩,neg.2.1⟩,hs,neg.2.2⟩
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact c
    exact a.1.1.card3 _ he
  intro e he f hf ne
  rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
  · exact (ne rfl).elim
  · rw [inter_comm]
    exact Nat.le_of_lt_succ (neg.1 f hf)
  · exact Nat.le_of_lt_succ (neg.1 e he)
  exact a.1.1.linear _ he _ hf ne
end JSP621
