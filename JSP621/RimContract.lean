module
public import JSP621.RimCoincidence
public import JSP621.WitnessContract

/-! Contract the unique coincidence at positions 0 and 1.
The five-cycle calculation selects positions 2 and 5. -/
@[expose] public section
namespace JSP621.Exterior.Six
open Finset
variable {α : Type*} [DecidableEq α] {B : Family α} {p : Pos → Finset α}

private theorem exchange {X P Q : Finset α} (e : rank B (P ∪ Q) ≤ 2)
    (rp : rank B P = 2) (rq : rank B Q = 2) :
    rank B (X ∪ P) = rank B (X ∪ Q) := by
  have a := absorb e rp (show P ⊆ X ∪ P from subset_union_right)
  rw [union_comm] at e
  have b := absorb e rq (show Q ⊆ X ∪ Q from subset_union_right)
  rw [← a,← b,union_assoc,union_assoc,union_comm P Q]

theorem contracted (ht : 5 ≤ spanRank B p univ)
    (hp : ∀ i, (p i).card = 2) (hs : ∀ i, rank B (p i) = 2)
    (inj : Function.Injective p) (hm : ∀ i, Meet B (p i) (p (i+1)))
    (low : rank B (p 0 ∪ p 1) ≤ 2) :
    4 ≤ col (spanRank B p) 2 ∧ Clean p 2 := by
  have lamp := fun {j : Pos} (ne : j ≠ 0) => only_one ht hs inj hm (i:=0) low ne
  have eq : rank B (p 0 ∪ p 1) = 2 :=
    le_antisymm low ((hs 0).symm.le.trans (rank_mono _ subset_union_left))
  have swap := fun X => exchange (X:=X) low (hs 0) (hs 1)
  let q : Fin 5 → Finset α := ![p 1,p 2,p 3,p 4,p 5]
  have count : ∀ i, (q i).card = 2 := by
    intro i
    fin_cases i <;> exact hp _
  have single : ∀ i, spanRank B q {i} = 2 := by
    intro i
    simp only [spanRank,singleton_biUnion]
    fin_cases i <;> exact hs _
  have all : 5 ≤ spanRank B q univ := by
    have e : (univ : Finset Pos).biUnion p = (univ : Finset (Fin 5)).biUnion q ∪ p 0 := by
      rw [show (univ : Finset Pos) = {0,1,2,3,4,5} by decide,
        show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
      simp only [biUnion_insert,singleton_biUnion]
      exact union_comm _ _
    have covered : p 1 ⊆ (univ : Finset (Fin 5)).biUnion q := fun _ h =>
      mem_biUnion.mpr ⟨0,mem_univ _,h⟩
    unfold spanRank at ht ⊢
    rw [e,swap,union_eq_left.mpr covered] at ht
    exact ht
  have adj : ∀ i, spanRank B q {i,i+1} = 3 := by
    intro i
    simp only [spanRank,biUnion_insert,singleton_biUnion]
    fin_cases i
    · exact (lamp (j:=1) (by decide)).1
    · exact (lamp (j:=2) (by decide)).1
    · exact (lamp (j:=3) (by decide)).1
    · exact (lamp (j:=4) (by decide)).1
    change rank B (p 5 ∪ p 1) = 3
    rw [← swap]
    exact (lamp (j:=5) (by decide)).1
  obtain ⟨r1,W1,h1,w1⟩ := lamp (j:=1) (by decide)
  obtain ⟨r5,W5,h5,w5⟩ := lamp (j:=5) (by decide)
  change rank B (p 1 ∪ p 2) = 3 at r1
  change rank B (p 5 ∪ p 0) = 3 at r5
  change Realized W1 (p 1) (p 2) at w1
  change Realized W5 (p 5) (p 0) at w5
  have hg : ∀ i, spanRank B q {i,i+1,i+2} = spanRank B q {i,i+2} := by
    intro i
    fin_cases i
    · exact generation hs inj hm 1
    · exact generation hs inj hm 2
    · exact generation hs inj hm 3
    · have gen := generation hs inj hm 4
      simp only [arc3,spanRank,biUnion_insert,singleton_biUnion] at gen ⊢
      change rank B (p 4 ∪ (p 5 ∪ p 0)) = rank B (p 4 ∪ p 0) at gen
      change rank B (p 4 ∪ (p 5 ∪ p 1)) = rank B (p 4 ∪ p 1)
      rw [← union_assoc,← swap,← swap,union_assoc]
      exact gen
    simp only [spanRank,biUnion_insert,singleton_biUnion]
    change rank B (p 5 ∪ (p 1 ∪ p 2)) = rank B (p 5 ∪ p 2)
    have bound := contracted_witness_rank w5.witness w5.symm.witness w1.symm.witness
      w1.witness h5 h1 (inj.ne (by decide)) subset_union_left subset_union_right
      (hp 0) (hp 1) (hs 0) (hs 1) eq r5 (by rwa [union_comm])
    refine le_antisymm ((rank_mono B ?_).trans_eq bound) (rank_mono B ?_)
    · intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    exact union_subset_union (Subset.refl _) subset_union_right
  have sep : ∀ i, Disjoint (q i) (q (i+1)) := by
    have dis : ∀ j ≠ (0 : Pos), Disjoint (p j) (p (j+1)) := by
      intro j ne
      obtain ⟨_,_,_,w⟩ := lamp ne
      exact w.disjoint
    intro i
    fin_cases i
    · exact dis 1 (by decide)
    · exact dis 2 (by decide)
    · exact dis 3 (by decide)
    · exact dis 4 (by decide)
    have le := r5.symm.le.trans (rank_mono B (show p 5 ∪ p 0 ⊆ p 0 ∪ p 1 ∪ p 5 from
      union_subset subset_union_right (subset_union_left.trans subset_union_left)))
    exact (Five.away w5.symm.witness h5 subset_union_left eq le).symm.mono_right subset_union_right
  have witness : ∀ i ∈ ({1,4} : Finset Five.Pos), ∃ A ⊆ q 0 ∪ p 0, ∃ W ⊆ B, Witness W A (q i) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨p 1,subset_union_left,W1,h1,w1.witness⟩
    exact ⟨p 0,subset_union_right,W5,h5,w5.symm.witness⟩
  obtain ⟨rank4,clean⟩ := Five.clean_column all single adj hg count sep
    (show rank B (q 0 ∪ p 0) = 2 by rw [union_comm];exact eq) witness
  refine ⟨?_,?_⟩
  · simp only [col,spanRank,biUnion_insert,singleton_biUnion] at rank4 ⊢
    change 4 ≤ rank B (p 2 ∪ p 5)
    rw [union_comm];exact rank4
  intro k hk j ne
  change k ∈ ({2,5} : Finset Pos) at hk
  obtain ⟨i,hi,ik⟩ : ∃ i ∈ ({1,4} : Finset (Fin 5)), q i = p k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨1,by decide,rfl⟩
    exact ⟨4,by decide,rfl⟩
  rw [← ik]
  by_cases j0 : j = 0
  · rw [j0]; exact (clean i hi).1
  obtain ⟨l,lj⟩ : ∃ l, q l = p j := by
    fin_cases j
    · exact (j0 rfl).elim
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  rw [← lj]
  exact (clean i hi).2 l (fun e => ne (inj (ik.symm.trans ((congrArg q e).trans lj))))

end JSP621.Exterior.Six
