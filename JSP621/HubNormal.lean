module
public import JSP621.SharedReserve

/-! Normal piece at the centre. The three shared vertices reserve
three uncharged incidences. A further reduction would saturate
the slots and force a protected incidence, contradicting reservation. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D S K : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ} {Q : Finset (Occ α)}
local notation "N" => (insert T G)
variable (d : SharedRow H G A D T g) (k : SharedCost (insert T G) K S T (g 6) c)
include d k

theorem kn : ∀ e ∈ K, e.Nonempty := fun _ h => d.hn _ (del_subset _ _ (k.sub h))

theorem hub_sub : S ⊂ N := lt_of_le_of_lt (isClosedIn_of_mem_comps k.special).1
  (lt_of_le_of_lt k.sub (del_strict (verts_mono d.sub d.hub.1)))

theorem hub_lost : (incidences N K).card + deg N (g 6) ≤ 3 * (N \ K).card := by
  have lost := triple_lost_budget d.tr.linear.card3 (k.sub.trans (del_subset _ _))
  have pt := (removed_subset (singleton_subset_iff.mpr (verts_mono d.sub d.hub.1))).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono k.sub))
  have dl := sum_le_sum_of_subset (f := deg N) pt
  rw [sum_singleton] at dl
  omega

theorem hub_free (q : Family G S Q) (pos : ∀ a ∈ Q, 0 < score S a.1 a.2) :
    amount S Q + Q.card + 3 ≤ (incidences N S).card := by
  have sub := (d.hub_sub k).1
  have lost : ∀ v ∈ T, 1 ≤ deg (N \ S) v := by
    intro v hv
    obtain ⟨e,he,ve,ce⟩ := d.spoke hv
    have no : e ∉ S := fun es => disjoint_singleton_right.mp
      (mem_filter.mp (k.sub ((isClosedIn_of_mem_comps k.special).1 es))).2 ce
    exact one_le_deg (mem_verts_of_mem (mem_sdiff.mpr ⟨d.sub he,no⟩) ve)
  have low : ∀ v ∈ T, ∀ a ∈ Q, v ∉ a.2 := by
    intro v hv a ha va
    have val := q.1 _ ha
    have hi := (show Valid G a.1 a from ⟨val.1,Subset.refl _,val.2.2⟩).degree va
    have t1 : deg (S \ a.1) v ≥ 1 := one_le_deg (mem_verts_of_mem
      (mem_sdiff.mpr ⟨k.ts,fun h => d.tr.new (val.1 h)⟩) hv)
    have := (d.degrees _ hv).2.2
    have := split_degree sub v
    have := split_degree val.2.1 v
    have := lost v hv
    omega
  have fs : positions (N \ S) T ⊆ incidences N S :=
    positions_subset _ (fun _ h => mem_verts_of_mem k.ts h)
  have le := shared_free d.rob sub q pos fs (fun p hp => low _ (mem_inter.mp (mem_sigma.mp hp).2).2)
  have count := sum_le_sum lost
  rw [sum_const,smul_eq_mul,mul_one,d.three] at count
  rw [incidence_degree] at le
  omega

theorem hub_regular (q : Family (S.erase T) S Q) (pos : ∀ a ∈ Q, 0 < score S a.1 a.2) :
    Family G S Q ∧ amount S Q + Q.card + 3 ≤ (incidences N S).card := by
  have old : S.erase T ⊆ G := fun _ he =>
    (mem_insert.mp ((d.hub_sub k).1 (mem_of_mem_erase he))).resolve_left (mem_erase.mp he).1
  have f : Family G S Q := ⟨fun _ h => ⟨(q.1 _ h).1.trans old,(q.1 _ h).2⟩,q.2⟩
  exact ⟨f,d.hub_free k f pos⟩

theorem hub_bound (q : Family (S.erase T) S Q) (le : gap S Q ≤ 4)
    (pos : ∀ a ∈ Q, 0 < score S a.1 a.2) :
    6 * value unitCost S ≤ 2 * ((incidences N S).card : ℤ) + 6 := by
  have := (d.hub_regular k q pos).2
  have : amount S Q ≤ 2 * Q.card := total_le_twice _ _ _ _
  unfold gap excess at le
  omega

private theorem nonnegative (eq : 3 * value unitCost S = ((incidences N S).card : ℤ) + 3) :
    Nonnegative (charge G) G S := by
  obtain ⟨P,hp⟩ := exists_maximizing G S
  apply (nonnegative_iff hp).mpr
  have := d.hub_free k hp.1 hp.2.1
  have : amount S P ≤ 2 * P.card := total_le_twice _ _ _ _
  have := d.base_charge (d.hub_sub k).1 k.ts
  unfold excess
  omega

set_option maxHeartbeats 500000 in
theorem hub_normal (sm : SharedInd N T) (more : 3 < (incidences N S).card)
    (many : 5 ≤ (N \ K).card) (q : Family (S.erase T) S Q)
    (le : gap S Q ≤ 4) (pos : ∀ a ∈ Q, 0 < score S a.1 a.2)
    (tie : gap S Q = 4 → ∀ a ∈ Q, score S a.1 a.2 = 2) (one : c S = 1) : False := by
  obtain ⟨f,free⟩ := d.hub_regular k q pos
  have two : amount S Q ≤ 2 * Q.card := total_le_twice _ _ _ _
  have slack := k.slack
  have dv := k.degree
  have b := d.hub_bound k q le pos
  have eq : 3 * value unitCost S = ((incidences N S).card : ℤ) + 3 := by omega
  have all := tie (by unfold gap excess at le ⊢;omega)
  have ne : Q.Nonempty := by
    by_contra! emp
    have zero : amount S Q = 0 := by simp [emp,amount,total]
    unfold gap excess at le
    omega
  have ks := lt_of_le_of_lt k.sub (del_strict (verts_mono d.sub d.hub.1))
  have sum := (d.aggregate ks k.slot (fun C => if C = S then 3 else 0) (by
    intro C hc
    split
    next e => subst C;omega
    next e => rw [add_zero];exact (k.ordinary C (mem_erase.mpr ⟨e,hc⟩)).2.2.1)).2
  rw [sum_ite_eq',ite_eq_left k.special] at sum
  have sat : (∑ C ∈ comps K, c C) + 1 = (N \ K).card := by
    have := k.slots
    have := d.hub_lost k
    have := k.lower
    omega
  have s := d.hub_sub k
  have pair := select_intact (charge G) (fun _ _ => by unfold charge;split <;>decide)
    (component_connected (d.kn k) k.special) (fun _ h => d.hn _ (s.1 h))
    (k.crit.component (d.kn k) k.special) (fun _ h => (d.tr.linear.card3 _ (s.1 h)).le)
    (d.nonnegative k eq) (fun C hc => d.marked_select sm (lt_trans hc s)) Q f
  obtain ⟨a,ha⟩ := ne
  have v := q.1 _ ha
  have lim := d.rob a ⟨v.2.1.trans s.1,(v.mono s.1).2⟩
  rw [positions_add s.1 v.2.1] at lim
  have full := all a ha
  unfold score at full
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (positions (N \ S) a.2).card by omega)
  have pi := positions_subset _ v.support hp
  obtain ⟨r,hr,_,bad⟩ := d.reserve_off k sat k.special one pi
  exact bad p pi rfl (pair a ha (all a ha) _ (mem_inter.mp (mem_sigma.mp hp).2).2 _ (point_mem hr))

end JSP621.Score.SharedRow
