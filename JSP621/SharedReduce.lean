module
public import JSP621.SharedOrdinary

/-! Exact slack and support at a vertex of degree at least four.
Only the component containing T can be outside the ordinary class. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G A D K S : System α} {T : Finset α}
  {g : ℕ → α} {v : α}
local notation "N" => (insert T G)
variable (d : SharedRow H G A D T g)
include d

private theorem retained (out : v ∉ T) (dv : 4 ≤ deg N v) (hk : K ⊆ del N {v})
    (tk : tau K = tau (del N {v})) (ck : Critical K) : T ∈ K := by
  by_contra no
  have hv := mem_verts_of_deg_pos (show 0 < deg N v by omega)
  have s := lt_of_le_of_lt hk (del_strict hv)
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.hn _ (s.1 he)
  choose! c hc using fun C (hm : C ∈ comps K) =>
    d.side (lt_of_le_of_lt (isClosedIn_of_mem_comps hm).1 s)
      (fun ht => no ((isClosedIn_of_mem_comps hm).1 ht))
      (ck.component kn hm) (component_connected kn hm)
  obtain ⟨slots,sum⟩ := d.aggregate s (c := c) (fun C h => (hc C h).2.1) (fun _ => 0)
    fun C h => by rw [add_zero];exact (hc C h).2.2.1
  rw [sum_const_zero] at sum
  have b := d.vertex_bound hv hk tk (err := 0) (by omega)
  have sg : K ⊂ del N {v} := ⟨hk,fun rev =>
    no (rev (mem_del_of_not_mem (mem_insert_self _ _) out))⟩
  have := card_lt_card sg
  have := card_sdiff_add_card_eq_card s.1
  have := card_eq_card_del_add_deg N v
  have := card_le_card ((removed_subset (singleton_subset_iff.mpr hv)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk)))
  rw [card_singleton] at this
  omega

private theorem prepare (r : SharedSpecial S T) (s : S ⊂ N) (cr : Critical S)
    (co : Connected S) :
    ∃ k : ℕ, Slots N S k ∧
    ((∃ Q, Family (S.erase T) S Q ∧ gap S Q ≤ 4 ∧
      (∀ a ∈ Q, 0 < score S a.1 a.2) ∧
      (gap S Q = 4 → ∀ a ∈ Q, score S a.1 a.2 = 2)) ∧ k = 1 ∨
      (value unitCost S = 3 ∧ Copy S ∧ S.card = 5 ∧ Compatible S) ∧ k = 2) ∧
    6 * value unitCost S ≤ 2 * ((incidences N S).card : ℤ) + 3 * k + 9 := by
  have one := one cr (fun e he => d.hn e (s.1 he)) N
  rcases r with ⟨Q,f,g,t⟩ | alt
  · let P := Q.filter fun a => 0 < score S a.1 a.2
    have pq : P ⊆ Q := filter_subset _ _
    have hp : Family (S.erase T) S P := ⟨fun _ ha => f.1 _ (pq ha),
      fun _ ha _ hb => f.2 (pq ha) (pq hb)⟩
    have pos : ∀ a ∈ P, 0 < score S a.1 a.2 := fun _ ha => (mem_filter.mp ha).2
    have eq : gap S P = gap S Q := by
      have e : amount S P = amount S Q := sum_subset pq fun a ha bad =>
        Nat.eq_zero_of_not_pos (fun p => bad (mem_filter.mpr ⟨ha,p⟩))
      rw [gap,gap,e]
    have le := eq.le.trans g
    refine ⟨1,one,Or.inl ⟨⟨P,hp,le,pos,fun h _ ha => t (eq.symm.trans h) _ (pq ha)⟩,rfl⟩,?_⟩
    have := d.charged s.1 hp pos
    have : amount S P ≤ 2 * P.card := total_le_twice _ _ _ _
    unfold gap excess at le
    omega
  have two := compatible_slots one alt.2.2.2
  refine ⟨2,two,Or.inr ⟨alt,rfl⟩,?_⟩
  have := two.strict d.tr.co d.hn d.tr.crit s co.1
  have := alt.1
  omega

set_option maxHeartbeats 1000000 in
theorem reduce (sm : SharedInd N T) (out : v ∉ T) (dv : 4 ≤ deg N v) :
    ∃ K S c, SharedCost N K S T v c := by
  have hv := mem_verts_of_deg_pos (show 0 < deg N v by omega)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical
    (H := del N {v}) (fun _ h => d.hn _ (del_subset _ _ h))
  have ks := lt_of_le_of_lt hk (del_strict hv)
  have kn : ∀ e ∈ K, e.Nonempty := fun _ h => d.hn _ (ks.1 h)
  have keep := d.retained out dv hk tk ck
  obtain ⟨S,hs,ts⟩ := mem_biUnion.mp (show T ∈ (comps K).biUnion id by
    rw [biUnion_comps kn];exact keep)
  change T ∈ S at ts
  have sn := lt_of_le_of_lt (isClosedIn_of_mem_comps hs).1 ks
  have cr := ck.component kn hs
  have co := component_connected kn hs
  have result := sm S sn cr co ts
  obtain ⟨k,sk,base,le⟩ := d.prepare result sn cr co
  let L := (comps K).erase S
  choose! f hf using fun C (hm : C ∈ L) =>
    d.side (lt_of_le_of_lt (isClosedIn_of_mem_comps (mem_of_mem_erase hm)).1 ks)
      (fun ht => disjoint_left.mp (disjoint_of_comps kn (mem_of_mem_erase hm) hs
        (mem_erase.mp hm).1) ht ts) (ck.component kn (mem_of_mem_erase hm))
      (component_connected kn (mem_of_mem_erase hm))
  let c : System α → ℕ := fun C => if C = S then k else f C
  have ck' : c S = k := ite_eq_left rfl
  have sides : ∀ C ∈ L, Sharp N C (c C) := fun C h => by
    rw [show c C = f C from ite_eq_right (mem_erase.mp h).1];exact hf C h
  have slots : ∀ C ∈ comps K, Slots N C (c C) := by
    intro C hC
    by_cases eq : C = S
    · rwa [eq,ck']
    exact (sides _ (mem_erase.mpr ⟨eq,hC⟩)).2.1
  let z : ℤ := 6 * value unitCost S - 2 * ((incidences N S).card : ℤ) - 3 * c S
  have lim : z ≤ 9 := by unfold z;omega
  obtain ⟨cap,sum⟩ := d.aggregate ks slots (fun C => if C = S then z else 0) (by
    intro C hc
    split
    next e => subst C; unfold z; omega
    next ne => rw [add_zero];exact (sides _ (mem_erase.mpr ⟨ne,hc⟩)).2.2.1)
  rw [sum_ite_eq',ite_eq_left hs] at sum
  have b := d.vertex_bound hv hk tk (err := z) (by omega)
  have cn := card_sdiff_add_card_eq_card ks.1
  have de := card_eq_card_del_add_deg N v
  have := card_le_card hk
  have pt := (removed_subset (singleton_subset_iff.mpr hv)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have n := card_le_card pt
  rw [card_singleton] at n
  have ve := card_sdiff_add_card_eq_card (verts_mono ks.1)
  have sv : verts K = (verts N).erase v := eq_of_subset_of_card_le
    (fun _ hx => mem_erase.mpr ⟨fun e => (mem_sdiff.mp (pt (mem_singleton.mpr e))).2 hx,
      verts_mono ks.1 hx⟩) (by rw [card_erase_of_mem hv];omega)
  have cut : tau K + 1 = tau N := by
    have := tau_le_tau_del_add_one d.hn v
    have := d.tr.crit.strict_drop d.hn ks
    omega
  refine ⟨K,S,c,hk,cut,ck,keep,hs,ts,result,sides,slots,cap,by rwa [ck'],dv,sv,?_,?_⟩
  · have := d.tr.val
    rw [ordinary_value] at this ⊢
    omega
  unfold z at b
  omega

end JSP621.Score.SharedRow
