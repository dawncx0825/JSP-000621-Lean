module
public import JSP621.ColumnBinary
public import JSP621.ColumnTie

/-! One uniform estimate for each distinguished component in
§14.1–14.4, including the strict one-unit saving at a binary constraint. -/
@[expose] public section
namespace JSP621.Score.ColumnBill
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C : System α} {z : α}
  {T V X : Finset α} {fee : α → ℕ}
variable (d : ColumnBill H C z T V X fee)
include d

theorem pair_only (xc : X ∈ C) (two : X.card = 2) (nt : T ∉ C) :
    ColumnEstimate C z X fee := by
  have cl := d.cl
  have no : T ∉ C.erase X := fun h => nt (mem_of_mem_erase h)
  rw [columnOrd,ite_eq_left two,erase_eq_of_notMem no] at cl
  have rem : C \ C.erase X = {X} := by
    ext e
    simp only [mem_sdiff,mem_erase,mem_singleton]
    grind only
  have size : (C \ C.erase X).card = 1 := by rw [rem,card_singleton]
  obtain ⟨Q,hq,le⟩ := d.first.marked_pair (erase_subset X C) cl d.cr d.co
    (mem_sdiff.mpr ⟨xc,notMem_erase _ _⟩) two (by omega)
    (fun _ h ne => (ne (mem_singleton.mp (rem ▸ h))).elim) d.small d.pool
  obtain ⟨P,hp,lp,none,_⟩ := column_erase d.sizes hq V
  have fam : Family (columnBase C T V X) C P := by
    rw [columnBase,erase_eq_of_notMem nt,erase_right_comm]
    exact hp
  apply d.estimate_of_gap fam
  rw [columnPrice,columnPair,ite_eq_left (And.intro xc two)]
  unfold gap excess at le ⊢
  split
  · split <;> omega
  next out =>
    have := none fun h => out (mem_verts_of_mem h d.zv)
    split <;> omega

theorem estimate : ColumnEstimate C z X fee := by
  by_cases pair : X ∈ C ∧ X.card = 2
  · by_cases tc : T ∈ C
    · obtain ⟨Q,hq,le⟩ := d.pair_bound pair.1 pair.2 tc
      apply d.estimate_of_gap hq
      rw [columnPrice,columnPair,ite_eq_left pair,
        ite_eq_left (mem_verts_of_mem tc d.zt)]
      split <;> omega
    exact d.pair_only pair.1 pair.2 tc
  by_cases tc : T ∈ C
  · exact d.with_arm tc pair
  exact d.plain tc pair

end JSP621.Score.ColumnBill
