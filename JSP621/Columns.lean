module

public import JSP621.Rank

@[expose] public section

namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ} {B : Family α}

/-- Rank on subsets of cyclic positions, each carrying a pair of terminal points. -/
def spanRank (B : Family α) (p : Fin d → Finset α) (I : Finset (Fin d)) : ℤ :=
  rank B (I.biUnion p)

theorem span_bound (B : Family α) (p : Fin d → Finset α)
    (X Y U I : Finset (Fin d)) (hu : U ⊆ X ∪ Y) (hi : I ⊆ X ∩ Y) :
    spanRank B p U + spanRank B p I ≤ spanRank B p X + spanRank B p Y := by
  have hl : U.biUnion p ⊆ X.biUnion p ∪ Y.biUnion p := by
    rw [← union_biUnion]
    exact biUnion_subset_biUnion_of_subset_left p hu
  have hr : I.biUnion p ⊆ X.biUnion p ∩ Y.biUnion p :=
    subset_inter (biUnion_subset_biUnion_of_subset_left p (Subset.trans hi inter_subset_left))
      (biUnion_subset_biUnion_of_subset_left p (Subset.trans hi inter_subset_right))
  exact (add_le_add (rank_mono B hl) (rank_mono B hr)).trans (rank_submod B _ _)

set_option maxHeartbeats 1000000 in
/-- On the uncontracted cycle of §13.4 at least one column has rank ≥ 4.
Positions are numbered in cyclic order. The neighbor-generation hypotheses
are exactly the local equalities furnished by `two_witness_rank`. -/
theorem six_column (B : Family α) (p : Fin 6 → Finset α)
    (ht : 5 ≤ spanRank B p univ)
    (hs : ∀ i, spanRank B p {i} = 2)
    (ha : ∀ i, spanRank B p {i,i+1} = 3)
    (hg : ∀ i, spanRank B p {i,i+1,i+2} = spanRank B p {i,i+2}) :
    4 ≤ spanRank B p {0,3} ∨ 4 ≤ spanRank B p {1,4} ∨ 4 ≤ spanRank B p {2,5} := by
  have sm := span_bound B p
  have a := sm {0,3} {2,3} {0,2,3} {3} (by decide) (by decide)
  have b := sm {1,4} {3,4} {1,3,4} {4} (by decide) (by decide)
  have c := sm {2,5} {4,5} {2,4,5} {5} (by decide) (by decide)
  have a' := sm {0,2,3} {0,1,2} {0,1,2,3} {0,2} (by decide) (by decide)
  have b' := sm {1,3,4} {1,2,3} {1,2,3,4} {1,3} (by decide) (by decide)
  have c' := sm {2,4,5} {2,3,4} {2,3,4,5} {2,4} (by decide) (by decide)
  have d₀ := sm {0,1,2,3,4} {4,5,0} univ {4,0} (by decide) (by decide)
  have d₁ := sm {1,2,3,4,5} {5,0,1} univ {5,1} (by decide) (by decide)
  have e₀ := sm {0,1,2,3} {1,2,3,4} {0,1,2,3,4} {1,2,3} (by decide) (by decide)
  have e₁ := sm {1,2,3,4} {2,3,4,5} {1,2,3,4,5} {2,3,4} (by decide) (by decide)
  have f := sm {1,2,3} {2,3,4} {1,2,3,4} {2,3} (by decide) (by decide)
  have g := sm {1,2,3,4} {4,5} {1,2,3,4,5} {4} (by decide) (by decide)
  have h₀ : spanRank B p {0,1,2} = spanRank B p {0,2} := hg 0
  have h₁ : spanRank B p {1,2,3} = spanRank B p {1,3} := hg 1
  have h₂ : spanRank B p {2,3,4} = spanRank B p {2,4} := hg 2
  have h₄ : spanRank B p {4,5,0} = spanRank B p {4,0} := hg 4
  have h₅ : spanRank B p {5,0,1} = spanRank B p {5,1} := hg 5
  have ha₂ : spanRank B p {2,3} = 3 := ha 2
  have ha₃ : spanRank B p {3,4} = 3 := ha 3
  have ha₄ : spanRank B p {4,5} = 3 := ha 4
  have hs₃ := hs 3
  have hs₄ := hs 4
  have hs₅ := hs 5
  omega

/-- On a five-cycle resulting from a single contraction at 0, the
surviving column through its neighbors 1 and 4 has rank ≥ 4. -/
theorem contracted_column (B : Family α) (p : Fin 5 → Finset α)
    (ht : 5 ≤ spanRank B p univ)
    (hs : spanRank B p {1} = 2)
    (ha : spanRank B p {1,2} = 3)
    (hg : spanRank B p {4,0,1} = spanRank B p {4,1})
    (hg' : spanRank B p {2,3,4} = spanRank B p {2,4}) :
    4 ≤ spanRank B p {4,1} := by
  have a := span_bound B p {4,0,1} {1,2} {4,0,1,2} {1} (by decide) (by decide)
  have b := span_bound B p {4,0,1,2} {2,3,4} univ {2,4} (by decide) (by decide)
  omega


namespace Six

abbrev Pos := Fin 6
abbrev Rank := Finset Pos → ℤ

def arc3 (r : Rank) (i : Pos) := r {i,i+1,i+2}
def arc4 (r : Rank) (i : Pos) := r {i,i+1,i+2,i+3}
def arc5 (r : Rank) (i : Pos) := r {i,i+1,i+2,i+3,i+4}
def col (r : Rank) (i : Pos) := r {i,i+3}

/-- Local rank constraints after all opposition edges have rank three. -/
structure Cycle (r : Rank) : Prop where
  bound : ∀ X Y U I : Finset Pos, U ⊆ X ∪ Y → I ⊆ X ∩ Y → r U + r I ≤ r X + r Y
  total : 5 ≤ r univ
  single : ∀ i, r {i} = 2
  adj : ∀ i, r {i,i+1} = 3
  generate : ∀ i, arc3 r i = r {i,i+2}

variable {r : Rank}

theorem Cycle.extend3 (h : Cycle r) (i : Pos) : arc4 r i ≤ arc3 r i + 1 := by
  have sm := h.bound {i,i+1,i+2} {i+2,i+2+1} {i,i+1,i+2,i+3} {i+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [h.single,h.adj] at sm
  unfold arc4 arc3
  omega

theorem Cycle.extend4 (h : Cycle r) (i : Pos) : arc5 r i ≤ arc4 r i + 1 := by
  have sm := h.bound {i,i+1,i+2,i+3} {i+3,i+3+1} {i,i+1,i+2,i+3,i+4} {i+3}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [h.single,h.adj] at sm
  unfold arc5 arc4
  omega

theorem Cycle.five (h : Cycle r) (i : Pos) : 5 ≤ arc5 r i := by
  have sm := h.bound {i,i+1,i+2,i+3,i+4} {i+4,i+4+1,i+4+2} univ {i+4,i+4+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have gen := h.generate (i+4)
  have tot := h.total
  unfold arc3 at gen
  unfold arc5
  omega

theorem Cycle.four (h : Cycle r) (i : Pos) : 4 ≤ arc4 r i := by
  have := h.five i
  have := h.extend4 i
  omega

theorem Cycle.low (h : Cycle r) (i : Pos) (hl : col r i ≤ 3) : arc4 r i ≤ 4 := by
  have sm := h.bound {i,i+3} {i+2,i+2+1} {i,i+2,i+3} {i+3}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have sm' := h.bound {i,i+2,i+3} {i,i+1,i+2} {i,i+1,i+2,i+3} {i,i+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have gen := h.generate i
  rw [h.single,h.adj] at sm
  unfold arc3 at gen
  unfold col at hl
  unfold arc4
  omega

theorem Cycle.overlap4 (h : Cycle r) (i : Pos)
    (a : arc4 r i ≤ 4) (b : arc4 r (i+1) ≤ 4) : arc3 r (i+1) ≤ 3 := by
  have sm := h.bound {i,i+1,i+2,i+3} {i+1,i+1+1,i+1+2,i+1+3}
    {i,i+1,i+2,i+3,i+4} {i+1,i+1+1,i+1+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have h5 := h.five i
  unfold arc4 at a b
  unfold arc5 at h5
  unfold arc3
  omega

theorem Cycle.overlap3 (h : Cycle r) (i : Pos) (a : arc3 r i ≤ 3) :
    4 ≤ arc3 r (i+1) ∧ 4 ≤ arc3 r (i+2) := by
  have sm := h.bound {i,i+1,i+2} {i+1,i+1+1,i+1+2}
    {i,i+1,i+2,i+3} {i+1,i+1+1}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have sm' := h.bound {i,i+1,i+2} {i+2,i+2+1,i+2+2}
    {i,i+1,i+2,i+3,i+4} {i+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [h.adj] at sm
  rw [h.single] at sm'
  have h5 := h.five i
  have h4 := h.four i
  unfold arc4 at h4
  unfold arc5 at h5
  unfold arc3 at *
  omega

theorem Cycle.avoid_short (h : Cycle r) (i : Pos) (a : arc3 r i ≤ 3) :
    4 ≤ col r (i+1) := by
  by_contra! hc
  have a' : arc4 r i ≤ 4 := by have := h.extend3 i; omega
  have := h.overlap4 i a' (h.low (i+1) (by omega))
  have := (h.overlap3 i a).1
  omega

variable {α : Type*} [DecidableEq α] {B : Family α} {p : Pos → Finset α}

theorem shared_bound (B : Family α) (hp : ∀ i, (p i).card = 2)
    (i j : Pos) (hne : ¬ Disjoint (p i) (p j)) :
    spanRank B p {i,j} ≤ 3 := by
  have hn := Finset.not_disjoint_iff.mp hne
  obtain ⟨x,hx,hy⟩ := hn
  have hpos := card_pos.mpr (show (p i ∩ p j).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
  have hc := card_union_add_card_inter (p i) (p j)
  rw [hp,hp] at hc
  have hl := rank_card B (p i ∪ p j)
  simp only [spanRank,biUnion_insert,singleton_biUnion]
  omega

def Clean (p : Pos → Finset α) (i : Pos) : Prop :=
  ∀ k ∈ ({i,i+3} : Finset Pos), ∀ j : Pos, k ≠ j → Disjoint (p k) (p j)

private theorem clean_of_rank (h : Cycle (spanRank B p)) (hp : ∀ i, (p i).card = 2)
    (ha : ∀ i, Disjoint (p i) (p (i+1))) (i : Pos)
    (hc : 4 ≤ col (spanRank B p) i)
    (hs : ∀ j, j ≠ i+2 → j ≠ i+5 → 4 ≤ arc3 (spanRank B p) j) :
    Clean p i := by
  intro k hk j hkj
  have hd : j = k+1 ∨ k = j+1 ∨ j = k+2 ∨ k = j+2 ∨ {k,j} = ({i,i+3} : Finset Pos) := by
    have hall : ∀ a b c : Pos, b ∈ ({a,a+3} : Finset Pos) → b ≠ c →
        c = b+1 ∨ b = c+1 ∨ c = b+2 ∨ b = c+2 ∨
        {b,c} = ({a,a+3} : Finset Pos) := by decide +kernel
    exact hall i k j hk hkj
  have hshort : ∀ a b : Pos, b ∈ ({i,i+3} : Finset Pos) →
      (a = b ∨ b = a+2) → Disjoint (p a) (p (a+2)) := by
    intro a b hb hq
    have hall : ∀ m n r : Pos, r ∈ ({m,m+3} : Finset Pos) →
        (n = r ∨ r = n+2) → n ≠ m+2 ∧ n ≠ m+5 := by decide +kernel
    obtain ⟨hn,hn'⟩ := hall i a b hb hq
    by_contra hnd
    have ht := hs a hn hn'
    rw [h.generate] at ht
    have := shared_bound B hp a (a+2) hnd
    omega
  rcases hd with h₁|h₁|h₁|h₁|h₁
  · rw [h₁]; exact ha k
  · rw [h₁]; exact (ha j).symm
  · rw [h₁]; exact hshort k k hk (Or.inl rfl)
  · rw [h₁]; exact (hshort j k hk (Or.inr h₁)).symm
  · by_contra hnd
    have := shared_bound B hp k j hnd
    rw [h₁] at this
    unfold col at hc
    omega

/-- A rank-four column with no terminal in any other pair, in the
absence of equalities between adjacent planes. If some three-position
arc has low rank, take the column through its middle position. -/
theorem clean_column (h : Cycle (spanRank B p)) (hp : ∀ i, (p i).card = 2)
    (ha : ∀ i, Disjoint (p i) (p (i+1))) :
    ∃ i, 4 ≤ col (spanRank B p) i ∧ Clean p i := by
  by_cases hlow : ∃ i, arc3 (spanRank B p) i ≤ 3
  · obtain ⟨i,hi⟩ := hlow
    have hb := h.avoid_short i hi
    refine ⟨i+1,hb,clean_of_rank h hp ha (i+1) hb ?_⟩
    intro j hj hj'
    have hall : ∀ i j : Pos, j ≠ i+1+2 → j ≠ i+1+5 →
        j = i+1 ∨ j = i+2 ∨ i = j+1 ∨ i = j+2 := by decide +kernel
    rcases hall i j hj hj' with hs|hs|hs|hs
    · rw [hs]; exact (h.overlap3 i hi).1
    · rw [hs]; exact (h.overlap3 i hi).2
    · by_contra! he
      have hh := (h.overlap3 j (by omega)).1
      rw [← hs] at hh
      omega
    · by_contra! he
      have hh := (h.overlap3 j (by omega)).2
      rw [← hs] at hh
      omega
  · have hb : ∀ i, 4 ≤ col (spanRank B p) i → Clean p i := by
      intro i hc
      refine clean_of_rank h hp ha i hc ?_
      intro j _ _
      have := not_exists.mp hlow j
      omega
    rcases six_column B p h.total h.single h.adj h.generate with h₀|h₁|h₂
    · exact ⟨0,h₀,hb 0 h₀⟩
    · exact ⟨1,h₁,hb 1 h₁⟩
    · exact ⟨2,h₂,hb 2 h₂⟩
end Six


/-- Connect the two concrete witness patterns to the uncontracted case.
The opposing cycle is numbered in cyclic order, not by labels of F. -/
theorem Six.clean_of_witness {p : Fin 6 → Finset α}
    (ht : 5 ≤ spanRank B p univ)
    (hp : ∀ i, (p i).card = 2)
    (hs : ∀ i, rank B (p i) = 2)
    (ha : ∀ i, rank B (p i ∪ p (i+1)) = 3)
    (hd : ∀ i, Disjoint (p i) (p (i+1)))
    (hw : ∀ i, ∃ W ⊆ B, ∃ W' ⊆ B, W ≠ W' ∧
      Witness W (p i) (p (i+1)) ∧ Witness W' (p (i+2)) (p (i+1))) :
    ∃ i, 4 ≤ Six.col (spanRank B p) i ∧ Six.Clean p i := by
  refine Six.clean_column ⟨span_bound B p,ht,?_,?_,?_⟩ hp hd
  · intro i
    simpa only [spanRank,singleton_biUnion] using hs i
  · intro i
    simpa only [spanRank,biUnion_insert,singleton_biUnion] using ha i
  · intro i
    obtain ⟨W,hb,W',hb',hne,hW,hW'⟩ := hw i
    have hgen := two_witness_rank hW hW' hb hb' hne subset_union_left subset_union_right
    simp only [Six.arc3,spanRank,biUnion_insert,singleton_biUnion]
    rw [← hgen]
    congr 1
    ac_rfl

namespace Five
abbrev Pos := Fin 5

theorem nonadjacent {p : Pos → Finset α}
    (ht : 5 ≤ spanRank B p univ)
    (hs : ∀ i, spanRank B p {i} = 2)
    (ha : ∀ i, spanRank B p {i,i+1} = 3)
    (hg : ∀ i, spanRank B p {i,i+1,i+2} = spanRank B p {i,i+2}) (i : Pos) :
    4 ≤ spanRank B p {i,i+2} := by
  have h₁ := span_bound B p {i,i+1,i+2} {i+2,i+2+1} {i,i+1,i+2,i+3} {i+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have h₂ := span_bound B p {i,i+1,i+2,i+3} {i+3,i+3+1,i+3+2} univ {i+3,i+3+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [ha,hs,hg] at h₁
  rw [hg] at h₂
  omega

/-- The two representatives at the contracted position are handled as one
rank-two flat. A third-rank witness incident with either representative
prevents its far terminal pair from sharing a point with either one. -/
theorem away {A P X : Finset α} {W : Family α}
    (hw : Witness W A P) (hb : W ⊆ B) (ha : A ⊆ X)
    (hr : rank B X = 2) (hh : 3 ≤ rank B (X ∪ P)) : Disjoint X P := by
  obtain ⟨J,_,H,hx,hj,hv,hf⟩ := closed_extension B X
  have hn : ¬ P ⊆ H := by
    intro hp
    have hlt := rank_mono B (union_subset hx hp)
    omega
  have he := (hw.outside hb hj hf (Subset.trans ha hx) hn).2
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  have ht := hw.terminals h₂
  rw [← he] at ht
  exact (mem_sdiff.mp ht).2 (hx h₁)

/-- The selected column has rank at least four and is disjoint from
all other pairs, including the second representative q at position 0. -/
theorem clean_column {p : Pos → Finset α} {q : Finset α}
    (ht : 5 ≤ spanRank B p univ)
    (hs : ∀ i, spanRank B p {i} = 2)
    (ha : ∀ i, spanRank B p {i,i+1} = 3)
    (hg : ∀ i, spanRank B p {i,i+1,i+2} = spanRank B p {i,i+2})
    (hp : ∀ i, (p i).card = 2)
    (hd : ∀ i, Disjoint (p i) (p (i+1)))
    (hq : rank B (p 0 ∪ q) = 2)
    (hw : ∀ i ∈ ({1,4} : Finset Pos), ∃ A ⊆ p 0 ∪ q, ∃ W ⊆ B, Witness W A (p i)) :
    4 ≤ spanRank B p {4,1} ∧
    ∀ i ∈ ({1,4} : Finset Pos), Disjoint (p i) q ∧
      ∀ j : Pos, i ≠ j → Disjoint (p i) (p j) := by
  have hn := nonadjacent ht hs ha hg
  have hsep : ∀ i : Pos, Disjoint (p i) (p (i+2)) := by
    intro i
    by_contra hnd
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hnd
    have hpos := card_pos.mpr (show (p i ∩ p (i+2)).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
    have hc := card_union_add_card_inter (p i) (p (i+2))
    rw [hp,hp] at hc
    have hl := rank_card B (p i ∪ p (i+2))
    have hm := hn i
    simp only [spanRank,biUnion_insert,singleton_biUnion] at hm
    omega
  refine ⟨hn 4,?_⟩
  intro i hi
  obtain ⟨A,hA,W,hb,hW⟩ := hw i hi
  constructor
  · have hr : 3 ≤ rank B (p 0 ∪ q ∪ p i) := by
      have hr' : rank B (p 0 ∪ p i) = 3 := by
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · have h₀ := ha 0
          simp only [spanRank,biUnion_insert,singleton_biUnion] at h₀
          exact h₀
        · have h₄ := ha 4
          simp only [spanRank,biUnion_insert,singleton_biUnion] at h₄
          rw [union_comm]
          exact h₄
      exact hr'.symm.le.trans (rank_mono B (union_subset_union subset_union_left (Subset.refl _)))
    exact (away hW hb hA hq hr).symm.mono_right subset_union_right
  · intro j hne
    have ht' : ∀ a b : Pos, a ≠ b → b = a+1 ∨ a = b+1 ∨ b = a+2 ∨ a = b+2 := by decide
    rcases ht' i j hne with h|h|h|h
    · rw [h]; exact hd i
    · rw [h]; exact (hd j).symm
    · rw [h]; exact hsep i
    · rw [h]; exact (hsep j).symm
end Five
end JSP621.Exterior
