module
public import JSP621.ColumnBill

/-! The two-thirds estimate, including a strict saving at a charged
endpoint of the pair. This endpoint cannot lie inside an intact block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C O : System α} {z : α}
  {T V X : Finset α} {fee : α → ℕ} {Q : Finset (Occ α)}

theorem column_erase (three : ∀ e ∈ C, e.card ≤ 3) (hq : Family O C Q) (X : Finset α) :
    ∃ P, Family (O.erase X) C P ∧ amount C Q ≤ amount C P + 2 ∧
      (X ∉ C → amount C Q ≤ amount C P) ∧
      (amount C Q = amount C P + 2 → ∃ b, Valid O C b ∧ score C b.1 b.2 = 2 ∧ X ∈ b.1) := by
  let P := Q.filter fun b => X ∉ b.1
  have pq : P ⊆ Q := filter_subset _ _
  have used : ∀ b ∈ Q \ P, X ∈ b.1 := fun b hb => Classical.byContradiction fun no =>
    (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,no⟩)
  have small : (Q \ P).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb a ha
    have bq := (mem_sdiff.mp hb).1
    have aq := (mem_sdiff.mp ha).1
    by_contra ne
    exact disjoint_left.mp ((hq.1 _ bq).disjoint_base (hq.1 _ aq) (hq.2 bq aq ne) three)
      (used b hb) (used a ha)
  have sum : amount C (Q \ P) + amount C P = amount C Q := sum_sdiff pq
  have le : amount C (Q \ P) ≤ 2 * (Q \ P).card := total_le_twice _ _ _ _
  refine ⟨P,⟨fun b hb => ⟨fun _ he => mem_erase.mpr ⟨fun eq =>
    (mem_filter.mp hb).2 (eq ▸ he),(hq.1 b (pq hb)).1 he⟩,(hq.1 b (pq hb)).2⟩,
    fun _ hb _ ha => hq.2 (pq hb) (pq ha)⟩,by omega,?_,?_⟩
  · intro no
    have empty : Q \ P = ∅ := eq_empty_of_forall_notMem fun _ hb =>
      no ((hq.1 _ (mem_sdiff.mp hb).1).2.1 (used _ hb))
    have := card_eq_zero.mpr empty
    omega
  intro eq
  obtain ⟨b,one⟩ := card_eq_one.mp (show (Q \ P).card = 1 by omega)
  have hb : b ∈ Q \ P := one.symm ▸ mem_singleton_self _
  have two : amount C (Q \ P) = 2 := by omega
  rw [one,amount,total,sum_singleton] at two
  exact ⟨b,hq.1 b (mem_sdiff.mp hb).1,two,used b hb⟩

namespace ColumnBill
local notation "O₀" => columnBase C T V X
variable (d : ColumnBill H C z T V X fee)
include d

theorem sizes : ∀ e ∈ C, e.card ≤ 3 := by
  intro e he
  by_cases et : e = T
  · exact et.symm ▸ d.three.le
  by_cases pair : X.card = 2
  · by_cases ex : e = X
    · rw [ex,pair];decide
    exact (d.cl.1.1.card3 e (by rw [columnOrd,ite_eq_left pair];exact mem_erase.mpr ⟨et,mem_erase.mpr ⟨ex,he⟩⟩)).le
  exact (d.cl.1.1.card3 e (by rw [columnOrd,ite_eq_right pair];exact mem_erase.mpr ⟨et,he⟩)).le

theorem paid (hq : Family O₀ C Q) :
    3 * (amount C Q : ℤ) + columnPair C X ≤ 2 * ∑ x ∈ verts C, (fee x : ℤ) := by
  have disc : ∃ Y ⊆ X, Y ⊆ verts C ∧ Y.card ≤ 1 ∧ (Y.card : ℤ) = columnPair C X ∧
      ∀ y ∈ Y, X ∈ C ∧ 0 < fee y := by
    unfold columnPair
    split
    · rename_i h
      obtain ⟨y,yx,pos⟩ := d.pair h.1 h.2
      exact ⟨{y},singleton_subset_iff.mpr yx,singleton_subset_iff.mpr (mem_verts_of_mem h.1 yx),
        by simp,by simp,by simpa using And.intro h.1 pos⟩
    exact ⟨∅,empty_subset _,empty_subset _,by simp,by simp,by simp⟩
  obtain ⟨Y,yx,yc,one,cost,pos⟩ := disc
  let w := fun x => 2 * fee x - (if x ∈ Y then 1 else 0)
  have add : ∀ Z, ∑ x ∈ Z, w x + (Z ∩ Y).card = 2 * ∑ x ∈ Z, fee x := by
    intro Z
    have eq : Z ∩ Y = Z.filter (· ∈ Y) := by ext;simp
    rw [eq,card_filter,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold w
    split
    · rename_i h
      have := (pos _ h).2
      omega
    omega
  have pay : ∀ b ∈ Q, 3 * score C b.1 b.2 ≤ ∑ x ∈ b.2, w x := by
    intro b hb
    have vb := hq.1 b hb
    have base := d.pay b vb
    have le := (card_le_card (show b.2 ∩ Y ⊆ Y from inter_subset_right)).trans one
    have amt := add b.2
    by_cases zero : (b.2 ∩ Y).card = 0
    · unfold score
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨yb,yy⟩ := mem_inter.mp hy
    have ep : (positions (C \ b.1) b.2).Nonempty :=
      ⟨⟨X,y⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨(pos _ yy).1,fun xb =>
        (mem_erase.mp (vb.1 xb)).1 rfl⟩,mem_inter.mpr ⟨yx yy,yb⟩⟩⟩
    have := card_pos.mpr ep
    unfold score
    omega
  have agg := sum_le_sum pay
  rw [←mul_sum,←sum_biUnion hq.2] at agg
  have sub : Q.biUnion Prod.snd ⊆ verts C := by
    intro x hx
    obtain ⟨b,hb,xb⟩ := mem_biUnion.mp hx
    exact (hq.1 b hb).support xb
  have final : 3 * amount C Q ≤ ∑ x ∈ verts C, w x :=
    agg.trans (sum_le_sum_of_subset sub)
  have eq := add (verts C)
  rw [inter_eq_right.mpr yc] at eq
  rw [←Nat.cast_sum]
  omega

theorem estimate_of_gap (hq : Family O₀ C Q)
    (le : gap C Q ≤ columnPrice C z X + 4 * columnPair C X) :
    ColumnEstimate C z X fee := by
  have := d.paid hq
  unfold gap excess at le
  unfold ColumnEstimate
  omega

end ColumnBill
end JSP621.Score
