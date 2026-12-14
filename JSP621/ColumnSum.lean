module
public import JSP621.ColumnTotal

/-! The three estimates, with integer rounding retained at a pair. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
local notation "S" => (outliers K V X)
local notation "M" => distinguished K V X
variable (m : ColumnEdit H N A g K X E i j)
include m

theorem total (r s : ℕ) (re : ∀ x ∈ E \ X, Far K V X x → 1 ≤ r)
    (se : ∀ x ∈ P j \ X, Far K V X x → 1 ≤ s) :
    6 * (value unitCost K - 2 * (if X.card = 2 then 1 else 0)) +
      (if X.card = 2 then 1 else 0) ≤
      2 * (3 * ((F).card : ℤ) + (Q).card + (E \ X).card) +
      3 * (↑(((F).card + r + s) - 1) + 2 * ((M).card : ℤ) + 2 +
        (if X.card = 3 then 2 else 0)) := by
  choose! c hc using fun C (h : C ∈ comps K) => m.price h
  have ss : S ⊆ comps K := filter_subset _ _
  have cap := m.cap c (fun _ h => (hc _ (ss h)).1 h) r s re se
  have eq : (∑ C ∈ comps K, if C ∈ S then (c C : ℤ) else columnPrice C (g 0) X) =
      (↑(∑ C ∈ S, c C) : ℤ) + ∑ C ∈ M, columnPrice C (g 0) X := by
    rw [← sum_sdiff ss,add_comm]
    congr 1
    · rw [Nat.cast_sum]
      exact sum_congr rfl fun C h => ite_eq_left h
    exact sum_congr rfl fun C h => ite_eq_right (mem_sdiff.mp h).2
  have hi := sum_le_sum (s:=comps K) fun C h => (hc C h).2
  have kn : ∀ e ∈ K, e.Nonempty := fun _ => m.no_empty
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,value_sum unitCost kn,m.pair_sum,eq] at hi
  have := m.price_sum
  have := m.incidence_sum
  omega

theorem estimate (r s b : ℕ) (re : ∀ x ∈ E \ X, Far K V X x → 1 ≤ r)
    (se : ∀ x ∈ P j \ X, Far K V X x → 1 ≤ s)
    (allow : X ∈ K → separate K V X → 1 ≤ b) :
    6 * (value unitCost K - 2 * (if X.card = 2 then 1 else 0)) +
      (if X.card = 2 then 1 else 0) ≤
      2 * (3 * ((F).card : ℤ) + (Q).card + (E \ X).card) +
      3 * (↑(((F).card + r + s) - 1) + 4 + 4 * (if V ∈ K then 0 else 1) +
        2 * (b : ℤ) + (if X.card = 3 then 2 else 0)) := by
  have := m.total r s re se
  have := m.special_count b allow
  by_cases vk : V ∈ K <;> simp only [vk,ite_true,ite_false] at * <;> omega

theorem emptyE (eq : E = ∅) : L = T := by
  subst E
  apply erase_eq_of_notMem
  intro mem
  have := (m.col.linear m.host).card3 _ (mem_insert_of_mem mem)
  simp at this

theorem pair_limit (two : X.card = 2) (e3 : E.card = 3) (r s b : ℕ)
    (re : ∀ x ∈ E \ X, Far K V X x → 1 ≤ r)
    (se : ∀ x ∈ P j \ X, Far K V X x → 1 ≤ s)
    (allow : X ∈ K → separate K V X → 1 ≤ b)
    (low : 6 * (value unitCost K - 2) ≥ 18 + 12 * ((F).card : ℤ) +
        12 * (if V ∈ K then 0 else 1)) :
    1 + 2 * (F).card ≤ ((F).card + r + s - 1) + 2 * b := by
  have hi := m.estimate r s b re se allow
  have sx := (m.removed.resolve_left fun eq => by simp [eq] at e3).2.1
  have := card_sdiff_add_card_eq_card sx
  have pc := (m.col.single (m.col.sing j m.jr)).1
  simp only [unpaid,two,pc,ite_true,show ¬(2:ℕ) = 3 by decide,ite_false] at hi
  omega

theorem triple_limit (three : X.card = 3) (eq : E = ∅) (b : ℕ)
    (allow : X ∈ K → separate K V X → 1 ≤ b)
    (low : 6 * value unitCost K ≥ 18 + 12 * (((T) \ K).card : ℤ) +
      12 * (if V ∈ K then 0 else 1)) :
    2 * ((T) \ K).card ≤ (((T) \ K).card - 1) + 2 * b := by
  have hi := m.estimate 0 0 b (by simp [eq]) (by
    intro y hy
    exact ((mem_sdiff.mp hy).2 (m.full three (mem_sdiff.mp hy).1)).elim) allow
  rw [m.emptyE eq] at hi
  simp only [unpaid,three,eq,ite_true,show ¬(3:ℕ) = 2 by decide,ite_false,card_empty,
    empty_sdiff,Nat.cast_zero,add_zero,mul_zero,sub_zero] at hi
  omega

end JSP621.Score.ColumnEdit
