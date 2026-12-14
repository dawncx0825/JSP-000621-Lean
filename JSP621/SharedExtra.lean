module
public import JSP621.SharedReserve
public import JSP621.P3Reserve

/-! If the marked side is exceptional and there is an additional
deletion, saturation excludes two ordinary sides. The one remaining
side has two slots. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S C : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "L" => (Finset.erase (comps K) S)
variable (d : SharedRow H G A D T g) (k : SharedCost (insert T G) K S T (g 6) c)
include d k

private theorem no_five (sat : (∑ C ∈ comps K, c C) + 1 = (N \ K).card)
    (hc : C ∈ L) (one : c C = 1) (high : 2 ≤ value unitCost C)
    (small : (incidences N C).card ≤ 5) : False := by
  obtain ⟨ne,ck⟩ := mem_erase.mp hc
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.hn _ (del_subset _ _ (k.sub he))
  have s : C ⊂ N := lt_of_le_of_lt (isClosedIn_of_mem_comps ck).1
    (lt_of_le_of_lt k.sub (del_strict (verts_mono d.sub d.hub.1)))
  have r := k.crit.component kn ck
  have co := component_connected kn ck
  have cg : C ⊆ G := by
    intro e he
    refine (mem_insert.mp (s.1 he)).resolve_left ?_
    rintro rfl
    exact disjoint_left.mp (disjoint_of_comps kn ck k.special ne) he k.ts
  have cl := d.tr.old.sub cg
  have sm : size C < size H := by have := size_sub s.1;have := d.tr.small;omega
  have ind := d.first.smaller C cl sm
  obtain ⟨Q,hq⟩ := exists_maximizing C C
  have num := ind C (Subset.refl _) r co Q hq
  have hq' : Maximizing N C Q :=
    ⟨⟨fun a ha => ⟨(hq.1.1 a ha).1.trans s.1,(hq.1.1 a ha).2⟩,hq.1.2⟩,hq.2.1,
      fun P hp => hq.2.2 P ⟨fun a ha => ⟨(hp.1 a ha).2.1,(hp.1 a ha).2⟩,hp.2⟩⟩
  have bud := d.rob.budget s.1 hq'
  have count : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  have nn : 0 ≤ excess (value unitCost C) (amount C Q) := by unfold excess;omega
  have ip := weak_intact unitCost (fun _ _ => le_rfl) co cl.1.edges_nonempty r
    (fun _ he => (cl.1.1.card3 _ he).le) ((nonnegative_iff hq).mpr nn)
    (fun A ha => ind A ha.1) Q hq.1
  have reserve : ∀ p ∈ incidences N C, (∀ y ∈ verts C, CanPrescribe C {p.2,y}) → False := by
    intro p hp pair
    obtain ⟨q,hq,_,bad⟩ := d.reserve_off k sat ck one hp
    exact bad p hp rfl (pair _ (point_mem hq))
  have no : ∀ a ∈ Q, score C a.1 a.2 = 1 := by
    intro a ha
    have pos := hq.2.1 a ha
    have le : score C a.1 a.2 ≤ 2 := Nat.sub_le _ _
    by_contra neg
    have full : score C a.1 a.2 = 2 := by omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (positions (N \ C) a.2).card from
      lt_of_lt_of_le (by decide) (d.rob.intact s.1 (hq'.1.1 a ha) full))
    exact reserve _ (positions_subset _ (hq.1.1 a ha).support hp)
      (ip a ha full _ (mem_inter.mp (mem_sigma.mp hp).2).2)
  have low := num.1.resolve_right (by
    intro alt
    have many := (k.slot C ck).strict d.tr.co d.hn d.tr.crit s co.1
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (incidences N C).card by omega)
    exact reserve _ hp (alt.2.2 _ (point_mem hp)))
  have eq : amount C Q = Q.card := by
    unfold amount total
    rw [sum_congr rfl no,sum_const,smul_eq_mul,mul_one]
  have gap : excess (value unitCost C) (amount C Q) < 2 := by
    apply lt_of_le_of_ne low
    intro he
    unfold excess at low
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    have := num.2 he a ha
    have := no a ha
    omega
  unfold excess at gap
  omega

theorem extra_piece (ex : value unitCost S = 3 ∧ Copy S ∧ S.card = 5 ∧ Compatible S)
    (two : c S = 2) (inc : 4 ≤ (incidences N S).card) (j : 5 ≤ (N \ K).card) :
    (N \ K).card = 5 ∧ ∃ C, L = {C} ∧ Slots N C 2 := by
  have dv := k.degree
  have val := ex.1
  have slack := k.slack
  have five : (N \ K).card = 5 := by omega
  refine ⟨five,?_⟩
  have hv := verts_mono d.sub d.hub.1
  have sub := lt_of_le_of_lt k.sub (del_strict hv)
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.hn _ (sub.1 he)
  have vals : ∑ C ∈ L, value unitCost C = 3 := by
    have add := add_sum_erase (comps K) (value unitCost) k.special
    rw [value_sum unitCost kn] at add
    have := k.lower
    omega
  have pos : ∑ C ∈ L, (incidences N C).card ≤ 7 := by
    have lost := triple_lost_budget d.tr.linear.card3 sub.1
    have pt := (removed_subset (singleton_subset_iff.mpr hv)).trans
      (sdiff_subset_sdiff (Subset.refl _) (verts_mono k.sub))
    have dl := sum_le_sum_of_subset (f := deg N) pt
    rw [sum_singleton] at dl
    have add := add_sum_erase (comps K) (fun C => (incidences N C).card) k.special
    have := positions_bound N K
    omega
  have counts := add_sum_erase (comps K) c k.special
  have upper := k.slots
  have fee : ∑ C ∈ L, c C ≤ 2 := by omega
  have low : (L).card ≤ ∑ C ∈ L, c C := by
    have z : ∀ C ∈ L, 1 ≤ c C := fun C h => by have := (k.ordinary _ h).1;omega
    simpa using sum_le_sum z
  have many : 0 < (L).card := by
    by_contra! hh
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh),sum_empty] at vals
    contradiction
  by_cases singleton : (L).card = 1
  · obtain ⟨C,eq⟩ := card_eq_one.mp singleton
    have hc : C ∈ L := by rw [eq];simp
    rw [eq,sum_singleton] at vals pos
    obtain ⟨_,slots,bound,_⟩ := k.ordinary _ hc
    have cc : c C = 2 := by have := (k.ordinary _ hc).1;omega
    exact ⟨C,eq,cc ▸ slots⟩
  have sat : (∑ C ∈ comps K, c C) + 1 = (N \ K).card := by omega
  obtain ⟨C,B,ne,eq⟩ := card_eq_two.mp (show (L).card = 2 by omega)
  have hc : C ∈ L := by rw [eq];simp
  have hb : B ∈ L := by rw [eq];simp
  rw [eq,sum_pair ne] at vals pos fee
  have oc := (k.ordinary C hc).1
  have ob := (k.ordinary B hb).1
  have strict : ∀ Y ∈ L, c Y < (incidences N Y).card := by
    intro Y hy
    have yc := (mem_of_mem_erase hy)
    exact (k.slot Y yc).strict d.tr.co d.hn d.tr.crit
      (lt_of_le_of_lt (isClosedIn_of_mem_comps yc).1 sub) (nonempty_of_mem_comps yc)
  have := strict _ hc
  have := strict _ hb
  rcases le_or_gt 2 (value unitCost C) with high|small
  · exact (d.no_five k sat hc (by omega) high (by omega)).elim
  exact (d.no_five k sat hb (by omega) (by omega) (by omega)).elim

end JSP621.Score.SharedRow
