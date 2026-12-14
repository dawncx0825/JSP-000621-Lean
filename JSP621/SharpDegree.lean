module
public import JSP621.SharpDelete

/-! Sharp vertex deletion. A mixed edge rules out the last possible
value-four equality case using only one free position. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H O K : System α} {P : Finset (Occ α)} {x : α}

theorem Step.sharp_vertex (h : Step H O P) (rob : Robust H) (hx : x ∈ verts H)
    (hk : K ⊆ del H {x}) (tk : tau K = tau (del H {x})) (ck : Critical K) :
    6 * value unitCost H + 3 * (H \ K).card + 2 * deg H x +
      12 * ((verts H \ verts K).card : ℤ) ≤ 51 ∧
    (4 ≤ value unitCost H → 3 ≤ deg H x →
      ∀ e ∈ H, x ∈ e → ∀ z ∈ e, x ≠ z → 3 ≤ deg H z) := by
  have s : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  obtain ⟨c,hc,cap,sum,tie⟩ := h.sharp_sum rob s ck
  have sub := (removed_subset (singleton_subset_iff.mpr hx)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  have hd := sum_le_sum_of_subset (f := deg H) sub
  rw [card_singleton] at hh
  rw [sum_singleton] at hd
  have hl := lost_budget h.ha s.1
  have he := card_sdiff_add_card_eq_card s.1
  have hv := card_sdiff_add_card_eq_card (verts_mono s.1)
  have hsub := card_le_card hk
  have hdeg := card_eq_card_del_add_deg H x
  have ht := tau_le_tau_del_add_one h.ha.edges_nonempty x
  have hp := ordinary_value H
  have hpk := ordinary_value K
  refine ⟨by omega,?_⟩
  intro h4 dx e hm hx' z hz ne
  by_contra! low
  have all := tie (by omega)
  have count : ∑ C ∈ comps K, c C = 2 := by omega
  rw [sum_congr rfl (fun D hD => (all D hD).1),sum_const,smul_eq_mul] at count
  obtain ⟨C,hC⟩ := card_eq_one.mp (show (comps K).card = 1 by omega)
  have hck : C = K := by
    have k := biUnion_comps (h.ha.mono s.1).edges_nonempty
    rw [hC, singleton_biUnion] at k
    exact k
  subst C
  have him := positions_bound H K
  rcases low_contact_or_slack h.ha hk ⟨e,hm,hx',z,hz,ne,by omega⟩ with err|⟨D,hD,f⟩
  · rw [hC,sum_singleton] at err
    omega
  have hd' := (all D hD).2 f
  rw [hC,mem_singleton] at hD
  subst D
  omega

theorem Step.sharp_bound (h : Step H O P) (rob : Robust H) (hx : x ∈ verts H) :
    6 * value unitCost H + 5 * deg H x ≤ 39 := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H {x})).edges_nonempty
  have s : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  have sub := (removed_subset (singleton_subset_iff.mpr hx)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  rw [card_singleton] at hh
  have := card_le_card hk
  have := card_eq_card_del_add_deg H x
  have := card_sdiff_add_card_eq_card s.1
  have := (h.sharp_vertex rob hx hk tk ck).1
  omega

theorem Step.sharp_upper (h : Step H O P) (rob : Robust H) (hs : Sparse H) :
    value unitCost H ≤ 3 := by
  by_contra! high
  have hm := sparse_count h.ha hs h.co.1
  have hh : ∃ x ∈ verts H, 3 ≤ deg H x := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := deg H) (g := fun _ => 2)
      (fun x hx => Nat.le_of_lt_succ (hu x hx))
    rw [sum_deg_eq h.ha.1,sum_const,smul_eq_mul] at hd
    have ht := h.cr.twice_tau h.ha.edges_nonempty h.co
    rw [ordinary_value] at high
    have := h.co.1.card_pos
    omega
  have hl : ∃ x ∈ verts H, deg H x ≤ 2 := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := fun _ => 3) (g := deg H) hu
    rw [sum_deg_eq h.ha.1,sum_const,smul_eq_mul] at hd
    omega
  obtain ⟨x,hx,dx,e,he,hxe,y,hye,ne,dy⟩ := mixed_edge h.co hh hl
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H {x})).edges_nonempty
  exact (not_le.mpr (show deg H y < 3 by omega)) ((h.sharp_vertex rob hx hk tk ck).2 high dx e he hxe y hye ne)

end JSP621.Score
