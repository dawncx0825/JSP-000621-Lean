module
public import JSP621.ColumnPay
public import JSP621.ColumnPivot

/-! When no old incidences were deleted, the loss on the extra
ordinary triple must be exactly two. The corresponding block is
intact and does not use the upper row. -/
@[expose] public section
namespace JSP621.Score.ColumnBill
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C : System α} {z : α}
  {T V X : Finset α} {fee : α → ℕ}
variable (d : ColumnBill H C z T V X fee)
include d

theorem ordinary (np : ¬ (X ∈ C ∧ X.card = 2)) : ClassQ (C.erase T) := by
  have cl := d.cl
  unfold columnOrd at cl
  split at cl
  · rename_i two
    rwa [erase_eq_of_notMem (show X ∉ C from fun h => np ⟨h,two⟩)] at cl
  exact cl

theorem raised (tc : T ∈ C) (np : ¬ (X ∈ C ∧ X.card = 2)) :
    (∃ Q, Family ((C.erase T).erase V) C Q ∧ gap C Q ≤ 4) ∨
    value unitCost C ≤ 3 ∧
      ∀ Y ⊆ verts C, Y.card = 4 → z ∉ Y → 2 ≤ deg C z → ∑ x ∈ Y, deg C x ≤ 9 := by
  have nt : ∅ ≠ T := fun h => by have := d.three;rw [←h,card_empty] at this;omega
  have cl := d.ordinary np
  have out : ∅ ∉ C := by
    intro h
    exact notMem_empty _ ((cl.1.edges_nonempty _ (mem_erase.mpr ⟨nt,h⟩)).choose_spec)
  obtain ⟨U,nu,ds⟩ := d.pool
  have := d.small
  rcases d.first.pivot tc d.three d.zt cl d.cr d.co d.linear d.zv d.low
      (by omega) ⟨U,by omega,ds⟩ nt (fun h => (out h).elim) with good|bad
  · left
    have no : ∅ ∉ (C.erase T).erase V := fun h => out (mem_of_mem_erase (mem_of_mem_erase h))
    rwa [columnBase,erase_eq_of_notMem no] at good
  exact Or.inr bad.2

theorem tie (tc : T ∈ C) (_xc : X ∈ C) (three : X.card = 3) (high : 3 ≤ value unitCost C)
    (zero : ∀ x ∈ verts C, fee x = 0)
    (extra : ∃ Y ⊆ verts C, Y.card = 4 ∧ z ∉ Y ∧ 2 ≤ deg C z ∧ ∀ x ∈ Y, 3 ≤ deg C x) :
    ∃ b, Valid ((C.erase T).erase V) C b ∧ score C b.1 b.2 = 2 ∧ X ∈ b.1 := by
  have np : ¬ (X ∈ C ∧ X.card = 2) := by simp [three]
  rcases d.raised tc np with ⟨Q,hq,le⟩|⟨_,cheap⟩
  · obtain ⟨P,hp,bound,_,eq⟩ := column_erase d.sizes hq X
    have pay := d.paid hp
    have zf : (∑ x ∈ verts C, (fee x : ℤ)) = 0 := sum_eq_zero fun _ h => by rw [zero _ h];simp
    rw [zf,columnPair,ite_eq_right np] at pay
    apply eq
    unfold gap excess at le
    omega
  obtain ⟨Y,ys,ny,out,high,all⟩ := extra
  have low := cheap Y ys ny out high
  have hi := sum_le_sum all
  rw [sum_const,ny,smul_eq_mul] at hi
  omega

theorem with_arm (tc : T ∈ C) (np : ¬ (X ∈ C ∧ X.card = 2)) :
    ColumnEstimate C z X fee := by
  have nz := mem_verts_of_mem tc d.zt
  have size : X ∈ C → X.card = 3 := by
    intro xc
    have ne : X ≠ T := fun eq => d.zx (eq.symm ▸ d.zt)
    exact (d.ordinary np).1.1.card3 _ (mem_erase.mpr ⟨ne,xc⟩)
  rcases d.raised tc np with ⟨Q,hq,le⟩|⟨hi,cheap⟩
  · obtain ⟨P,hp,bound,none,_⟩ := column_erase d.sizes hq X
    apply d.estimate_of_gap hp
    rw [columnPair,ite_eq_right np,columnPrice,ite_eq_left nz]
    unfold gap excess at le ⊢
    by_cases xc : X ∈ C
    · rw [ite_eq_left (And.intro xc (size xc))];omega
    have := none xc
    split <;> omega
  rw [ColumnEstimate,columnPair,ite_eq_right np,columnPrice,ite_eq_left nz,←Nat.cast_sum]
  by_cases xc : X ∈ C
  · rw [ite_eq_left (And.intro xc (size xc))]
    omega
  obtain ⟨Y,ys,ny,out,high,all⟩ := d.save tc xc
  have low := cheap Y ys ny out high
  have lm := sum_le_sum all
  rw [sum_const,ny,smul_eq_mul,sum_add_distrib] at lm
  have : ∑ x ∈ Y, fee x ≤ ∑ x ∈ verts C, fee x := sum_le_sum_of_subset ys
  split <;> omega

theorem plain (nt : T ∉ C) (np : ¬ (X ∈ C ∧ X.card = 2)) :
    ColumnEstimate C z X fee := by
  have cl := d.ordinary np
  rw [erase_eq_of_notMem nt] at cl
  obtain ⟨P,hp⟩ := exists_maximizing C C
  have := d.small
  obtain ⟨le,_⟩ := d.first.smaller C cl (by omega) C (Subset.refl _) d.cr d.co P hp
  rcases le with le|⟨val,_,alt⟩
  · obtain ⟨Q,hq,lq,eq,_⟩ := column_erase d.sizes hp.1 V
    obtain ⟨Y,hy,ly,ey,_⟩ := column_erase d.sizes hq X
    have fam : Family (columnBase C T V X) C Y := by rwa [columnBase,erase_eq_of_notMem nt]
    apply d.estimate_of_gap fam
    rw [columnPair,ite_eq_right np,columnPrice]
    have n : ¬ z ∈ verts C → amount C P ≤ amount C Q := fun out =>
      eq (fun h => out (mem_verts_of_mem h d.zv))
    have x : ¬(X ∈ C ∧ X.card = 3) → amount C Q ≤ amount C Y := fun out =>
      ey (fun h => out ⟨h,cl.1.1.card3 _ h⟩)
    unfold gap excess
    unfold excess at le
    split
    · split
      · omega
      next no => have := x no; omega
    next no =>
      have := n no
      split
      · omega
      next miss => have := x miss; omega
  have yes : z ∈ verts C ∨ X ∈ C := by
    by_contra! no
    obtain ⟨x,dx⟩ := d.leaf no.1 no.2
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (show 0 < deg C x by omega))
    exact leaf_not_compatible he xe (cl.1.1.card3 _ he) (fun _ hf xf =>
      card_le_one.mp dx.le _ (mem_filter.mpr ⟨hf,xf⟩) _ (mem_filter.mpr ⟨he,xe⟩)) alt
  rw [ColumnEstimate,columnPair,ite_eq_right np,columnPrice,←Nat.cast_sum]
  rcases yes with zc|xc
  · rw [ite_eq_left zc];split <;> omega
  rw [ite_eq_left (And.intro xc (cl.1.1.card3 _ xc))]
  split <;> omega

end JSP621.Score.ColumnBill
