module
public import JSP621.RimRank

/-! Five consecutive pairs have full rank: the sixth is generated
by its neighbors. Their four consecutive two-pair ranks therefore sum
to at least eleven, excluding two coincidences anywhere on the cycle. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {B : Family α} {A P Q : Finset α}

theorem Realized.disjoint {W : Family α} (d : Realized W P Q) : Disjoint P Q :=
  disjoint_left.mpr fun _ x y => (mem_sdiff.mp (d.witness.terminals y)).2 x

theorem Meet.real (d : Meet B P Q) (hi : 2 < rank B (P ∪ Q)) :
    rank B (P ∪ Q) = 3 ∧ ∃ W ⊆ B, Realized W P Q :=
  ⟨le_antisymm d.le hi,d.resolve_left hi.not_ge⟩

namespace Six
variable {p : Pos → Finset α}

theorem generation (hs : ∀ i, rank B (p i) = 2) (inj : Function.Injective p)
    (hm : ∀ i, Meet B (p i) (p (i+1))) (i : Pos) :
    arc3 (spanRank B p) i = spanRank B p {i,i+2} := by
  have second : Meet B (p (i+2)) (p (i+1)) := by
    rw [show i+2 = i+1+1 by fin_cases i <;> decide]
    exact (hm _).symm
  have out := (hm i).generate second (inj.ne (by fin_cases i <;> decide)) (hs _) (hs _)
    subset_union_left subset_union_right
  simp only [arc3,spanRank,biUnion_insert,singleton_biUnion]
  rw [← out]
  congr 1
  ac_rfl

theorem path_sum (ht : 5 ≤ spanRank B p univ) (hs : ∀ i, rank B (p i) = 2)
    (inj : Function.Injective p) (hm : ∀ i, Meet B (p i) (p (i+1))) (i : Pos) :
    11 ≤ rank B (p i ∪ p (i+1)) + rank B (p (i+1) ∪ p (i+1+1)) +
      rank B (p (i+2) ∪ p (i+2+1)) + rank B (p (i+3) ∪ p (i+3+1)) := by
  have m := span_bound B p
  have five : 5 ≤ arc5 (spanRank B p) i := by
    have h := m {i,i+1,i+2,i+3,i+4} {i+4,i+4+1,i+4+2} univ {i+4,i+4+2}
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have gen := generation hs inj hm (i+4)
    unfold arc3 at gen
    unfold arc5
    omega
  have a := m {i,i+1} {i+1,i+1+1} {i,i+1,i+2} {i+1}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have b := m {i,i+1,i+2} {i+2,i+2+1} {i,i+1,i+2,i+3} {i+2}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have c := m {i,i+1,i+2,i+3} {i+3,i+3+1} {i,i+1,i+2,i+3,i+4} {i+3}
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  simp only [arc5,spanRank,biUnion_insert,singleton_biUnion,hs] at five a b c
  omega

theorem only_one (ht : 5 ≤ spanRank B p univ) (hs : ∀ i, rank B (p i) = 2)
    (inj : Function.Injective p) (hm : ∀ i, Meet B (p i) (p (i+1)))
    {i j : Pos} (low : rank B (p i ∪ p (i+1)) ≤ 2) (ne : j ≠ i) :
    rank B (p j ∪ p (j+1)) = 3 ∧ ∃ W ⊆ B, Realized W (p j) (p (j+1)) := by
  apply (hm j).real
  have step : ∀ k, rank B (p k ∪ p (k+1)) ≤ 2 →
      2 < rank B (p (k+1) ∪ p (k+1+1)) ∧
      2 < rank B (p (k+2) ∪ p (k+2+1)) ∧
      2 < rank B (p (k+3) ∪ p (k+3+1)) := by
    intro k h
    have := path_sum ht hs inj hm k
    have := (hm (k+1)).le
    have := (hm (k+2)).le
    have := (hm (k+3)).le
    omega
  have order : ∀ i j : Pos, j ≠ i →
      j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ i = j+1 ∨ i = j+2 := by decide
  rcases order i j ne with e|e|e|e|e
  · rw [e];exact (step i low).1
  · rw [e];exact (step i low).2.1
  · rw [e];exact (step i low).2.2
  · rw [e] at low
    exact lt_of_not_ge (fun h => (step j h).1.not_ge low)
  rw [e] at low
  exact lt_of_not_ge (fun h => (step j h).2.1.not_ge low)

end Six
end JSP621.Exterior
