module
public import JSP621.P3Saturated

/-! A degree-five deletion at value two has four slots, ten incidences,
and a component whose value exceeds its slot count. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α} {x : α}
  {c : System α → ℕ}

structure DegreeCut (H K : System α) (x : α) (c : System α → ℕ) : Prop where
  first : FirstQ H
  rob : Robust H
  point : x ∈ verts H
  eq : K = del H {x}
  cr : Critical K
  drop : tau H = tau K + 1
  sharp : ∀ C ∈ comps K, Sharp H C (c C)
  count : (H \ K).card = 5
  slots : ∑ C ∈ comps K, c C = 4
  pos : (incidences H K).card = 10
  val : value unitCost K = 5

theorem FirstQ.five_cut (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (hx : x ∈ verts H) (hd : 5 ≤ deg H x) : ∃ K c, DegreeCut H K x c := by
  have rob := h.three_contacts z
  have a := h.cl.1
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (a.mono (del_subset H {x})).edges_nonempty
  have s : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have st := h.step hp
  have drop : tau H = tau K + 1 := by
    have := h.cr.strict_drop a.edges_nonempty s
    have := tau_le_tau_del_add_one a.edges_nonempty x
    omega
  have edges := card_eq_card_del_add_deg H x
  have extra := card_sdiff_add_card_eq_card hk
  have cut := card_sdiff_add_card_eq_card s.1
  have sharp := (st.sharp_vertex rob hx hk tk ck).1
  have lost : verts H \ verts K = {x} := by
    have incl := (removed_subset (singleton_subset_iff.mpr hx)).trans
      (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
    exact (eq_of_subset_of_card_le incl (by rw [card_singleton];omega)).symm
  have budget := lost_budget a s.1
  rw [lost,sum_singleton] at budget
  have cnt := card_sdiff_add_card_eq_card (verts_mono s.1)
  rw [lost,card_singleton] at cnt
  rw [lost,card_singleton] at sharp
  obtain ⟨c,sh,cap,sum,_⟩ := st.sharp_sum rob s ck
  have v := ordinary_value K
  rw [ordinary_value] at eq
  have p := ordinary_value H
  exact ⟨K,c,h,rob,hx,eq_of_subset_of_card_le hk (by omega),ck,drop,sh,
    by omega,by omega,by omega,by omega⟩

namespace DegreeCut
variable (d : DegreeCut H K x c)
include d

theorem sub : K ⊆ del H {x} := d.eq.subset
theorem strict : K ⊂ H := lt_of_le_of_lt d.sub (del_strict d.point)
theorem edges : ∀ e ∈ K, e.Nonempty := (d.first.cl.1.mono d.strict.1).edges_nonempty
theorem matching : ∀ X ⊆ comps K, X.Nonempty →
    ∑ C ∈ X, c C < (X.biUnion (links H)).card := by
  intro X hX ne
  exact strict_matching d.first.co d.first.cl.1.edges_nonempty d.first.cr X c ne
    (fun C hc => ⟨nonempty_of_mem_comps (hX hc),
      lt_of_le_of_lt (isClosedIn_of_mem_comps (hX hc)).1 d.strict⟩)
    (fun _ ha _ hb n => disjoint_verts_of_comps (hX ha) (hX hb) n)
    (fun C hc => (d.sharp C (hX hc)).2.1.capacity)

theorem many (hc : C ∈ comps K) : c C < (incidences H C).card := by
  have t := d.matching {C} (singleton_subset_iff.mpr hc) (singleton_nonempty _)
  rw [sum_singleton,singleton_biUnion] at t
  exact t.trans_le (links_le_positions _ _)

theorem full : (comps K).biUnion (links H) = H \ K := by
  have ne : (comps K).Nonempty := by
    by_contra! no
    have := d.slots
    rw [no,sum_empty] at this
    contradiction
  have := d.matching _ (Subset.refl _) ne
  rw [d.slots] at this
  exact eq_of_subset_of_card_le (surviving_links H K) (by rw [d.count];omega)

theorem heavy : ∃ C ∈ comps K, (c C = 1 ∧ 2 ≤ value unitCost C ∧
    (incidences H C).card ≤ 5) ∨
    (c C = 2 ∧ value unitCost C = 3 ∧ (incidences H C).card ≤ 7) := by
  have v := (value_sum unitCost d.edges).trans d.val
  have s := d.slots
  obtain ⟨C,hc,h⟩ : ∃ C ∈ comps K, (c C : ℤ) < value unitCost C := by
    by_contra! no
    have := sum_le_sum no
    rw [← Nat.cast_sum,s,v] at this
    contradiction
  have bd : ∑ D ∈ (comps K).erase C, 3 * c D ≤
      ∑ D ∈ (comps K).erase C, 2 * (incidences H D).card := by
    apply sum_le_sum
    intro D hd
    have hd' := mem_of_mem_erase hd
    have := (d.sharp D hd').1
    have := d.many hd'
    omega
  have all := (positions_bound H K).trans d.pos.le
  rw [← sum_erase_add _ _ hc] at all s
  rw [← mul_sum,← mul_sum] at bd
  obtain ⟨cases,_,cap,_⟩ := d.sharp _ hc
  exact ⟨C,hc,by omega⟩

end DegreeCut
end JSP621.Score
