module
public import JSP621.RimContract

/-! Place the unique possible coincidence at the start of the
opposition cycle. The opposite pair of positions 2 and 5 then
forms a clean column, and all five other adjacencies have witnesses. -/
@[expose] public section
namespace JSP621.Exterior.Six
open Finset
variable {α : Type*} [DecidableEq α] {B : Family α} {p : Pos → Finset α}

theorem clean_rotation (ht : 5 ≤ spanRank B p univ)
    (hp : ∀ i, (p i).card = 2) (hs : ∀ i, rank B (p i) = 2)
    (inj : Function.Injective p) (hm : ∀ i, Meet B (p i) (p (i+1))) :
    ∃ i : Pos, 4 ≤ col (spanRank B p) (i+2) ∧ Clean p (i+2) ∧
      ∀ j, j ≠ i → rank B (p j ∪ p (j+1)) = 3 ∧
        ∃ W ⊆ B, Realized W (p j) (p (j+1)) := by
  by_cases low : ∃ i, rank B (p i ∪ p (i+1)) ≤ 2
  · obtain ⟨i,lo⟩ := low
    let q := fun j : Pos => p (i+j)
    have total : 5 ≤ spanRank B q univ := by
      refine ht.trans (rank_mono _ ?_)
      intro x hx
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j-i,mem_univ _,by simpa [q] using h⟩
    have qi : Function.Injective q := fun _ _ h => add_left_cancel (inj h)
    have qm : ∀ j, Meet B (q j) (q (j+1)) := by
      intro j
      unfold q
      rw [← add_assoc]
      exact hm _
    have ql : rank B (q 0 ∪ q 1) ≤ 2 := by simpa [q] using lo
    obtain ⟨r,c⟩ := contracted total (fun _ => hp _) (fun _ => hs _) qi qm ql
    refine ⟨i,?_,?_,fun _ ne => only_one ht hs inj hm lo ne⟩
    · simpa only [col,spanRank,biUnion_insert,singleton_biUnion,q,add_assoc] using r
    intro k hk j ne
    have sub : k-i ∈ ({2,2+3} : Finset Pos) := by
      simp only [mem_insert,mem_singleton] at hk ⊢
      rcases hk with rfl|rfl
      · left;abel
      right;abel
    have dis := c _ sub (j-i) (fun eq => ne (sub_left_injective eq))
    simpa [q] using dis
  push Not at low
  have edge := fun i => (hm i).real (low i)
  have sep : ∀ i, Disjoint (p i) (p (i+1)) := by
    intro i
    obtain ⟨_,_,_,w⟩ := edge i
    exact w.disjoint
  obtain ⟨j,r,c⟩ := clean_of_witness ht hp hs (fun i => (edge i).1) sep (by
    intro i
    obtain ⟨_,W,s,w⟩ := edge i
    obtain ⟨_,W',s',w'⟩ := edge (i+1)
    rw [show i+1+1 = i+2 by fin_cases i <;> decide] at w'
    exact ⟨W,s,W',s',w.different w'.symm (inj.ne (by fin_cases i <;> decide)),
      w.witness,w'.symm.witness⟩)
  refine ⟨j-2,?_,?_,fun k _ => edge k⟩ <;> rwa [sub_add_cancel]

end JSP621.Exterior.Six
