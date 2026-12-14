module
public import JSP621.P3Saturated

/-!
The two alternatives after clean cubic deletion. A connected remainder
contains an intact block. A disconnected remainder has exactly two
components of value one with at least two positions each.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α} {x : α} {c : System α → ℕ}

def P3One (H K : System α) : Prop :=
  Connected K ∧ ∃ a : Occ α, Valid H K a ∧ score K a.1 a.2 = 2 ∧ Nonnegative unitCost H K

def P3Two (H K : System α) : Prop :=
  ∃ A B : System α, A ≠ B ∧ comps K = {A,B} ∧ value unitCost A = 1 ∧
    value unitCost B = 1 ∧ 2 ≤ (incidences H A).card ∧ (incidences H A).card ≤ 4 ∧
      2 ≤ (incidences H B).card ∧ (incidences H B).card ≤ 4

private theorem p3_one_of_leaf (h : FirstQ H) (rob : Robust H) (s : K ⊂ H)
    (ck : Critical K) (co : Connected K) (low : LeafHit H K) (v : value unitCost K = 2)
    (cnt : (incidences H K).card = 6) : P3One H K := by
  obtain ⟨Q,hq⟩ := exists_maximizing H K
  have num := h.ih K s ck co Q hq
  have bd := num.1.resolve_right (fun a => low.incompatible (h.cl.1.mono s.1) a.2.2)
  have budget := low.free.contact_lt rob s.1 hq
  have le : amount K Q ≤ 2 * Q.card := total_le_twice K Q Prod.fst Prod.snd
  unfold excess at bd
  have nn : Nonnegative unitCost H K := (nonnegative_iff hq).mpr (by unfold excess;omega)
  have ex : ∃ a ∈ Q, score K a.1 a.2 = 2 := by
    by_contra! no
    have all : ∀ a ∈ Q, score K a.1 a.2 = 1 := by
      intro a ha
      have := hq.2.1 a ha
      have := no a ha
      have : score K a.1 a.2 ≤ 2 := Nat.sub_le _ _
      omega
    have eq : amount K Q = Q.card := by
      unfold amount total
      rw [sum_congr rfl all,sum_const,smul_eq_mul,mul_one]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact no a ha (num.2 (by unfold excess;omega) a ha)
  obtain ⟨a,ha,full⟩ := ex
  exact ⟨co,a,hq.1.1 a ha,full,nn⟩

theorem FirstQ.p3_pieces (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (dx : deg H x = 3) (low : NearLow H x) :
    P3One H (del H {x}) ∨ P3Two H (del H {x}) := by
  let K := del H {x}
  obtain ⟨c,d,cap,v,cnt⟩ := h.p3_clean z eq hx dx low
  have kn := (h.cl.1.mono (d.strict hx).1).edges_nonempty
  obtain ⟨C,hc,leaf⟩ := d.leaf dx
  have hard := h.three_contacts z
  have many : (comps K).card ≤ 2 := by
    have hsum := sum_le_sum (s:=comps K) (f:=fun _ => 1) (g:=fun D => c D)
      (fun D hd => by have := (d.sharp D hd).1;omega)
    rw [sum_const,smul_eq_mul,mul_one] at hsum
    exact hsum.trans cap
  have pos : 0 < (comps K).card := card_pos.mpr ⟨C,hc⟩
  rcases (show (comps K).card = 1 ∨ (comps K).card = 2 by omega) with one|two
  · left
    have all : comps K = {C} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
      (by rw [card_singleton];exact one.le)).symm
    have e : C = K := by
      have full : (comps K).biUnion id = K := biUnion_comps kn
      rwa [all,singleton_biUnion,id_eq] at full
    subst C
    exact p3_one_of_leaf h hard (d.strict hx) d.critical (component_connected kn hc) leaf v cnt
  right
  obtain ⟨A,B,ab,split⟩ := card_eq_two.mp two
  have ha : A ∈ comps K := by rw [split];simp
  have hb : B ∈ comps K := by rw [split];simp
  obtain ⟨ca,_,sa,_⟩ := d.sharp A ha
  obtain ⟨cb,_,sb,_⟩ := d.sharp B hb
  have pa := d.pos_min h hx ha
  have pb := d.pos_min h hx hb
  have vals : ∑ D ∈ comps K, value unitCost D = 2 := (value_sum unitCost kn).trans v
  have ids : ∑ D ∈ comps K, (incidences H D).card ≤ 6 := (positions_bound H K).trans cnt.le
  change ∑ D ∈ comps K, c D ≤ 2 at cap
  rw [split,sum_pair ab] at cap vals ids
  obtain ⟨a1,b1⟩ := P3.cubic_split (p:=value unitCost A) (q:=value unitCost B)
    (i:=(incidences H A).card) (k:=(incidences H B).card)
    vals (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨A,B,ab,split,a1,b1,by omega,by omega,by omega,by omega⟩

end JSP621.Score
