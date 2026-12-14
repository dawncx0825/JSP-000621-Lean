module
public import JSP621.RawSlots
public import JSP621.RawTransfer

/-! Special components have an actual leaf. The full one-slot bonus
on other components uses pair prescriptions only on proper subfamilies. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {G H K O C : System α}
  {a b : Occ α} {f j : Finset α} {u v x y p q : α}

theorem leaf_not_compatible {e : Finset α} {z : α}
    (he : e ∈ C) (hz : z ∈ e) (hc : e.card = 3) (hd : ∀ d ∈ C, z ∈ d → d = e) :
    ¬ Compatible C := by
  have deg1 : deg C z = 1 := le_antisymm
    (card_le_one.mpr fun d h k h' => (hd d (mem_filter.mp h).1 (mem_filter.mp h).2).trans
      (hd k (mem_filter.mp h').1 (mem_filter.mp h').2).symm)
    (one_le_deg (mem_verts_of_mem he hz))
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (e.erase z).card by
    rw [card_erase_of_mem hz,hc]; decide)
  obtain ⟨nt,ht⟩ := mem_erase.mp ht
  intro com
  obtain ⟨T,hT,h⟩ := com z (mem_verts_of_mem he hz) t (mem_verts_of_mem he ht)
  exact leaf_incomp deg1 he hz ht nt.symm T hT ⟨h (by simp),h (by simp)⟩

theorem raw_not_compatible (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card = 3) (hk : C ⊆ replaceTwo H a b f j)
    (h : f ∈ C ∨ j ∈ C) : ¬ Compatible C := by
  have dg := disjoint_verts_del H (a.2 ∪ b.2)
  have nu : u ∉ verts (exterior H a b) := fun hm =>
    disjoint_left.mp dg hm (mem_union_left _ s.first.inside)
  have nv : v ∉ verts (exterior H a b) := fun hm =>
    disjoint_left.mp dg hm (mem_union_right _ s.second.inside)
  have ne : u ≠ v := fun e => disjoint_left.mp s.dis s.first.inside (e.symm ▸ s.second.inside)
  rcases h with h|h
  · apply leaf_not_compatible h s.first.hit (h3 _ (mem_sdiff.mp r.outsideA).1)
    intro d hd hu
    rcases mem_insert.mp (hk hd) with h|h
    · exact h
    rcases mem_insert.mp h with rfl|h
    · exact (nu (r.supportB (mem_insert_of_mem (mem_erase.mpr ⟨ne,hu⟩)))).elim
    exact (nu (mem_verts_of_mem h hu)).elim
  apply leaf_not_compatible h s.second.hit (h3 _ (mem_sdiff.mp r.outsideB).1)
  intro d hd hv
  rcases mem_insert.mp (hk hd) with rfl|h
  · exact (nv (r.supportA (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hv⟩)))).elim
  exact (mem_insert.mp h).resolve_right fun hm => nv (mem_verts_of_mem hm hv)

theorem raw_piece {P : Finset (Occ α)} (h : Step H O P)
    (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing O C Q ∧
      (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd))
    (hk : K ⊆ replaceTwo H a b f j) (ck : Critical K) (ha : f ∈ K) (hb : j ∈ K)
    (hm : C ∈ comps K) :
    ∃ Q c, Family O C Q ∧ ((f ∈ C ∨ j ∈ C) → c = 2) ∧
      (f ∉ C → j ∉ C → Slots H C c) ∧
      2 * value unitCost C + (if f ∉ C ∧ j ∉ C then 1 else 0) ≤
        (amount H Q : ℤ) + c + (rawPos H (exterior H a b) K C).card := by
  have hn := h.ha.edges_nonempty
  have h3 := h.ha.1.card3
  have cn := (h.ha.mono (hk.trans (raw_subset s))).edges_nonempty
  have sub := (isClosedIn_of_mem_comps hm).1.trans hk
  have sc := lt_of_le_of_lt sub (r.raw_sub s h3)
  have cc := ck.component cn hm
  have co := component_connected cn hm
  obtain ⟨Q,hq,pair⟩ := ip C sc cc co
  by_cases side : f ∉ C ∧ j ∉ C
  · obtain ⟨c,cap,le⟩ := twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
      (fun e he => (h3 e he).le) h.ih sc cc co hq pair
    have hs : incidences H C ⊆ rawPos H (exterior H a b) K C := by
      unfold rawPos
      rw [inter_eq_left.mpr (verts_mono (raw_side_sub hk hm side.1 side.2))]
      exact component_positions hm
    have := card_le_card hs
    refine ⟨Q,c,hq.1,fun hh => (hh.elim side.1 side.2).elim,fun _ _ => cap,?_⟩
    rw [ite_eq_left side]
    omega
  have sp : f ∈ C ∨ j ∈ C := by tauto
  have he := (h.ih C sc cc co Q hq).1.resolve_right
    (fun e => raw_not_compatible s r h3 sub sp e.2.2)
  have := raw_restore_one s r h3 hk ha hb hm hq.1
  refine ⟨Q,2,hq.1,fun _ => rfl,fun hf hj => (side ⟨hf,hj⟩).elim,?_⟩
  rw [ite_eq_right side]
  unfold excess at he
  omega

end JSP621.Score
