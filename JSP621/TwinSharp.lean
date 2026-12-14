module
public import JSP621.DefectTie

/-! At the equality threshold one can prescribe a point of degree one
alongside two intact blocks. The component bonus uses the pair assertion
at excess one on proper subpieces. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b : Occ α} {P : Finset (Occ α)}

theorem Step.twin_estimate (h : Step H H P) (pairs : PairOK H)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {X : Finset α} (hx : Disjoint X (a.2 ∪ b.2)) (hxv : X ⊆ verts H)
    (hk : K ⊆ del H (X ∪ (a.2 ∪ b.2))) (ck : Critical K) :
    gap H P + 101 + 4 * (X.card : ℤ) + (positions H X).card <
      18 * ((tau H : ℤ) - tau K) := by
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  obtain ⟨hm,hl,hi⟩ := twin_budget ha hb hd h3 hx hk
  have hs := hk.trans (del_subset _ _)
  have hsub : K ⊂ H := by
    refine ⟨hs,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hm
    omega
  have kn := (h.ha.mono hs).edges_nonempty
  have hn := h.ha.edges_nonempty
  choose! R hR using fun C (hc : C ∈ comps K) =>
    pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
      (ck.component kn hc) (component_connected kn hc)
  let r := fun C => amount H (R C)
  have hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2*value unitCost C + 1 ≤ (r C : ℤ) + c + (incidences H C).card :=
    fun C hc => twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
      h3 h.ih (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
      (ck.component kn hc) (component_connected kn hc) (hR _ hc).1 (hR _ hc).2
  choose! c hc using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hC => (hc C hC).2)
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost kn, ← Nat.cast_sum,
    sum_const,nsmul_eq_mul,mul_one] at hsum
  have hcap : (∑ C ∈ comps K, c C) + 10 ≤ (H \ K).card + (comps K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]
      omega
    have hl' : (∑ C ∈ comps K, c C) < (links H K).card :=
      (strict_matching h.co hn h.cr _ c he
        (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
          (isClosedIn_of_mem_comps hC).1 hsub⟩)
        (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
        (fun _ hC => (hc _ hC).1.capacity)).trans_le (links_bound H K)
    have := he.card_pos
    omega
  have ht : (∑ C ∈ comps K, (r C : ℤ)) + 4 ≤ (amount H P : ℤ) :=
    twin_transfer ha hb hd sa sb h.hp hk (Q := R) (fun _ hC => (hR _ hC).1.1)
  rw [← Nat.cast_sum] at ht
  have hcard := card_verts_eq_del (union_subset hxv (union_subset ha.support hb.support))
  rw [card_union_of_disjoint hx,card_union_of_disjoint hd,ha.seven,hb.seven] at hcard
  have := card_le_card (verts_mono hk)
  have := card_sdiff_add_card_eq_card hs
  have := positions_bound H K
  unfold gap excess
  rw [ordinary_value] at hsum ⊢
  omega

theorem Step.twin_available (h : Step H H P) (pairs : PairOK H) (he : 0 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {x : α} (hx : x ∈ verts H \ (a.2 ∪ b.2))
    (hdx : 3 ≤ gap H P + deg H x) :
    Available (del H (a.2 ∪ b.2)) x := by
  by_contra hbad
  let R := del H (a.2 ∪ b.2)
  have hn := (h.ha.mono (del_subset H (a.2 ∪ b.2))).edges_nonempty
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hbad ⟨T,hT,hm⟩)
  obtain ⟨K,hk,heq,hcrit⟩ := reduce_critical (H := del R {x})
    (fun e he => hn _ ((del_subset R _) he))
  have hd' : del R {x} = del H ({x} ∪ (a.2 ∪ b.2)) := by
    ext e
    simp [R,del,and_comm,and_left_comm,and_assoc]
  rw [hd'] at hk
  have hbnd := h.twin_estimate pairs ha hb hd sa sb (X := {x})
    (disjoint_singleton_left.mpr (mem_sdiff.mp hx).2)
    (singleton_subset_iff.mpr (mem_sdiff.mp hx).1) hk hcrit
  rw [card_singleton,incidence_degree,sum_singleton] at hbnd
  have htau : tau H = tau K + 6 := by
    rw [heq,ht]
    exact twin_drop unitCost (fun _ _ => le_rfl) h.co h.ha.edges_nonempty h.cr
      (fun _ hh => (h.ha.1.card3 _ hh).le) h.ih h.hp he ha hb hd sa sb
  omega

theorem Step.twin_plus (h : Step H H P) (pairs : PairOK H) (he : 0 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (hd : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {x y z : α} (hx : x ∈ a.2) (hy : y ∈ b.2) (hz : z ∈ verts H \ (a.2 ∪ b.2))
    (hdz : 3 ≤ gap H P + deg H z) :
    CanPrescribe H {x,y,z} := by
  obtain ⟨T,hT,hzT⟩ := h.twin_available pairs he ha hb hd sa sb hz hdz
  obtain ⟨U,hU,hxU,hu⟩ := ha.single hx
  obtain ⟨V,hV,hyV,hv⟩ := hb.single hy
  have hl := twin_lower unitCost (fun _ _ => le_rfl) h.co h.ha.edges_nonempty h.cr
    (fun _ hh => (h.ha.1.card3 _ hh).le) h.ih h.hp he ha hb hd sa sb
  refine ⟨_,twin_complete ha hb sa sb hl hT hU hV (isTransversal_mono subset_union_left hu) hv,?_⟩
  simp [insert_subset_iff,hxU,hyV,hzT]

end JSP621.Score
