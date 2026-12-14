module
public import Std
@[expose] public section

/-! Ordinary triples only. Numeric implications and finite local checks for
JSP621. The host must prove the incidence, matching and induction hypotheses.
This file alone makes no claim about the Sidon constant. -/
namespace JSP621.P3

/-- The external count i refers to D, the strict slot count to B.
t intact interiors removed. u = 3t - (tau B - tau G).
j additional edges removed. All isolates are safe to discard. -/
theorem exact_drop {p i t u j S : Int}
    (ht : 1 ≤ t) (ht' : t ≤ 2) (hi : i ≤ 3*p + 1)
    (hu : 0 ≤ u) (hj : 0 ≤ j)
    (bal : p-t+9*u+2*j ≤ S)
    (charge : 6*S ≤ 2*(i-t+3*j) + 3*(2*t+j-1)) :
    u = 0 := by omega

/-- Delete a further unavailable point of residual degree d on f end edges.
The point may have become isolated, in which case f is positive. -/
theorem exterior_available {p i t d f j S : Int}
    (ht : t = 1 ∨ t = 2) (hi : i ≤ 3*p + 6 - 4*t)
    (hd : 0 ≤ d) (_hf : 0 ≤ f) (inc : 1 ≤ d+f) (hj : 0 ≤ j)
    (bal : p-t+2+2*d+2*j ≤ S)
    (charge : 6*S ≤ 2*(i-t+2*d-f+3*j) + 3*(2*t+d+j-1)) :
    False := by omega

/-- Obtain (5.1) from numerical induction, equality rigidity, and one-block
availability. No general three-point prescription is an input. -/
theorem local_charge {p i r s c : Int}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hi : 3*r+2*s ≤ i)
    (hc : c = 1 ∨ c = 2) (strict : c+1 ≤ i)
    (ih : 2*p ≤ 2*r+s+2 ∨ (p = 2 ∧ r = 0 ∧ s = 0 ∧ c = 2))
    (rigid : 2*p = 2*r+s+2 → 0 < 2*r+s → s = 0)
    (pair : 0 < r → i ≤ 3*r+1 → i ≤ 3*p+2 → c = 2) :
    6*p ≤ 2*i+3*c ∧
    (6*p = 2*i+3*c → c = 2 ∧ i = 3*(p-1) ∧
       ((p = 2 ∧ r = 0 ∧ s = 0) ∨ (r = p-1 ∧ s = 0))) := by omega

/-- One-slot piece of value at least two in a saturated reduction.
If no intact contact can be reserved, three defective blocks are needed. -/
theorem one_slot {p i r s : Int}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hi : 3*r+2*s ≤ i) (small : i ≤ 6)
    (ih : 2*p ≤ 2*r+s+2)
    (rigid : 2*p = 2*r+s+2 → s = 0)
    (reserve : 0 < r → False) :
    p = 2 ∧ s = 3 ∧ i = 6 := by
  have hn : r ≤ 0 := Int.not_lt.mp reserve
  omega

/-- There is a leaf among the positions in the low-neighbour cubic test.
That contact cannot be on any of the scored interiors. -/
theorem leaf_slack {p i r s c : Int}
    (_hr : 0 ≤ r) (hs : 0 ≤ s) (hi : 3*r+2*s+1 ≤ i)
    (hc : c = 1 ∨ c = 2) (_strict : c+1 ≤ i)
    (ih : 2*p ≤ 2*r+s+2)
    (charge : 6*p ≤ 2*i+3*c) :
    6*p < 2*i+3*c := by omega

/-- Total slack budget after removing v. A low neighbour supplies at
least one unit of strictness, represented by a. -/
theorem deletion {d j a S slots : Int}
    (caseD : (d = 4 ∧ a = 0) ∨ (d = 3 ∧ a = 1))
    (hj : 0 ≤ j) (bal : S = 2*d-4+2*j)
    (strict : slots ≤ d+j-1) (charge : 6*S+a ≤ 2*(2*d+3*j)+3*slots) :
    (d = 4 ∧ j = 0 ∧ slots = 3 ∧ S = 4) ∨
    (d = 3 ∧ j = 1 ∧ slots = 3 ∧ S = 4) ∨
    (d = 3 ∧ j = 0 ∧ 1 ≤ slots ∧ slots ≤ 2 ∧ S = 2) := by omega

/-- Both the d=4 and the j=1 cubic case have three slots and value four.
Three one-slots would have a value ≥2 requiring at least six positions. -/
theorem three_singles {p q r i k l : Int}
    (total : p+q+r = 4) (pos : i+k+l ≤ 9)
    (a : 2 ≤ i) (b : 2 ≤ k) (c : 2 ≤ l)
    (h : 2 ≤ p → 6 ≤ i) (h' : 2 ≤ q → 6 ≤ k)
    (h'' : 2 ≤ r → 6 ≤ l) : False := by omega

/-- If the single-slot piece needs six positions and its partner three,
neither can carry the leaf. The host proves the last premise via one_slot
and leaf_slack (at eight positions it is immediate). -/
theorem split_values {p q i k : Int}
    (total : p+q = 4) (pos : i+k ≤ 9) (a : 2 ≤ i) (b : 3 ≤ k)
    (ca : 6*p ≤ 2*i+3) (cb : 6*q ≤ 2*k+6)
    (reserve : 2 ≤ p → 6 ≤ i)
    (leaf : i = 6 → p = 2 → 6*q < 2*k+6) :
    p = 1 ∧ q = 3 ∧ 6 ≤ k ∧ k ≤ 7 := by omega

theorem large_piece {r s i : Int} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hi : 3*r+2*s ≤ i) (small : i ≤ 7) (ih : 6 ≤ 2*r+s+2)
    (rigid : 6 = 2*r+s+2 → s = 0) :
    r = 2 ∧ s = 0 := by omega

theorem cubic_split {p q i k : Int} (total : p+q = 2)
    (pos : i+k ≤ 6) (a : 2 ≤ i) (b : 2 ≤ k)
    (ca : 6*p ≤ 2*i+3) (cb : 6*q ≤ 2*k+3) :
    p = 1 ∧ q = 1 := by omega

theorem cubic_single {r s : Int} (hr : 0 ≤ r) (_hs : 0 ≤ s)
    (leaf : 3*r+2*s+1 ≤ 6) (ih : 4 ≤ 2*r+s+2)
    (rigid : 4 = 2*r+s+2 → s = 0) : 1 ≤ r := by omega

/-- Special piece contains a fresh leaf. A scored block using the new
leaf as an end cannot be intact. Only one defective interior may receive
the additional contact at v for free. -/
theorem special_charge {p r s i : Int}
    (_hr : 0 ≤ r) (hs : 0 ≤ s)
    (pay : 3*r+2*s ≤ i ∨ (1 ≤ s ∧ 3*r+2*s ≤ i+1))
    (ih : 2*p ≤ 2*r+s+2) :
    6*p ≤ 7+2*i := by omega

theorem leaf_replacement {j p q i k slots : Int}
    (hj : 0 ≤ j) (bal : 2+2*j ≤ p+q)
    (special : 6*p ≤ 7+2*i) (other : 6*q ≤ 2*k+3*slots)
    (pos : i+k ≤ 2+3*j) (strict : slots ≤ 1+j)
    (conn : j = 0 → slots = 0) : False := by omega

/-- The one-crossing private case uses a leaf on the crossing arm.
All new base edges transfer. Only one additional position is at v. -/
theorem private_leaf {j p q i k slots : Int}
    (hj : 0 ≤ j) (bal : 2+2*j ≤ p+q)
    (special : 6*p ≤ 6+2*i) (other : 6*q ≤ 2*k+3*slots)
    (pos : i+k ≤ 1+3*j) (strict : slots ≤ j) : False := by omega

theorem all_low {n m t : Int} (hm : 4 ≤ m)
    (low : 2*n = 3*m) (tau : 2*t ≤ m+1)
    (p : 9*t-2*n-2*m = 3) : False := by omega

theorem smallest_side {n m t : Int} (hm : 1 ≤ m)
    (low : 2*n = 3*m+3) (tau : 2*t ≤ m+1)
    (p : 9*t-2*n-2*m = 1) : m = 1 := by omega

/-- Two leaf edges of C cannot intersect. Remove their common vertex
and discard the two leaves. The remaining external positions include the
third leaf. Slots are counted in C. -/
theorem disjoint_arms {d j S : Int}
    (hd : d = 2 ∨ d = 3) (hj : 0 ≤ j)
    (bal : 2*d-2+2*j ≤ S)
    (charge : 6*S ≤ 2*(2*d-1+3*j)+3*(d+j-1)) : False := by omega

theorem two_same (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- In a candidate family containing the two disjoint arms, the two
leaves and their low neighbours account for at least six deficiencies.
An extra incidence is forced by connectivity or the third leaf. -/
theorem merge_sparse {n m : Int} (deficit : 7 ≤ 3*n-3*m) :
    m+2 ≤ n-1 := by omega

/-- If a cover of the identification saved a point, lifting it would
produce a minimum containing the incompatible pair. -/
theorem merge_cost {t u : Int} (lift : t ≤ u+1)
    (incompatible : t = u+1 → False) : t ≤ u := by
  by_cases he : t = u+1
  · exact (incompatible he).elim
  · omega

theorem merge_end {n m t u L : Int}
    (old : 9*t-2*n-2*m = 1) (lift : t ≤ u) (score : L ≤ 2)
    (ih : 2*(9*u-2*(n-1)-2*m) ≤ L+2 ∨ 9*u-2*(n-1)-2*m = 2) :
    False := by omega

end JSP621.P3
