module
public import JSP621.MarkedPair

/-!
Liu §4.1 at excess two. The numerical induction and the earlier pair
assertion give equality throughout the deletion of *any* positive block,
including the defective case.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a : Occ α} {P Q : Finset (Occ α)}

structure TightCut (H K : System α) (a : Occ α) (P : Finset (Occ α)) : Prop where
  strict : K ⊂ H
  co : Connected K
  verts_eq : verts K = verts H \ a.2
  links_eq : (links H K).card + 4 = (H \ K).card
  pos_eq : (incidences H K).card + 18 =
    3 * (H \ K).card + score H a.1 a.2
  bound : (links H K).card ≤ 4
  accounting : ∀ Q, Maximizing H K Q →
    gap K Q ≤ 2 ∧ (links H K).card + ((incidences H K).card : ℤ) + amount H Q ≤
      gap K Q + 2 + amount K Q
  exact_sum : 2 * value unitCost K + score H a.1 a.2 + 2 =
    (amount H P : ℤ) + (links H K).card + (incidences H K).card

theorem Step.scored_cut (h : Step H H P) (pairs : PairOK H) (eq : gap H P = 2)
    (ha : Valid H H a) (pos : 0 < score H a.1 a.2)
    (hk : K ⊆ del H a.2) (ck : Critical K) (tk : tau K = tau (del H a.2)) :
    TightCut H K a P := by
  obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := (show Valid H H a from ha)
  rw [hE] at ho hb
  have hs : score H a.1 a.2 = 2 - (contacts H k g).card := by rw [hE,hI]; rfl
  have h0 : (contacts H k g).card ≤ 1 := by omega
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset ha.support ha.nonempty)
  have ak := h.ha.mono hsub.1
  have kn := ak.edges_nonempty
  have hn := h.ha.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  rw [hI] at hk tk
  obtain ⟨hm,hl,hv⟩ := block_link_count hg hb hk
  have hval := scored_gain unitCost (fun _ _ => le_rfl) hsub.1 hv
    (by rw [tk]; exact Block.drop h.cr hn hg hb h0)
  have hpos := block_position_count h3 hg hb hk
  unfold gap excess at eq
  have he : K.Nonempty := by
    by_contra! hz
    have hv0 : value unitCost K = 0 := by simp [hz,value,verts,tau_empty]
    have htr := scored_transfer (Q := fun _ => ∅) h.hp hg ho hb h0 hk
      (by intro _ _; simp [Family])
    simp only [show amount H ∅ = 0 by simp [amount,total],Nat.cast_zero,sum_const_zero] at htr
    omega
  have co : Connected K := by
    choose! R hR using fun C (hc : C ∈ comps K) =>
      pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
        (ck.component kn hc) (component_connected kn hc)
    have hsum := scored_sum unitCost h.co hn h.cr hsub hl hm (fun C => amount H (R C))
      (fun _ => 1) (fun C hc => by
        simpa only [Nat.cast_one] using twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
          h3 h.ih (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
          (ck.component kn hc) (component_connected kn hc) (hR _ hc).1 (hR _ hc).2)
    have htrans := scored_transfer (Q := R) h.hp hg ho hb h0 hk (fun _ hc => (hR _ hc).1.1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] at hsum
    apply connected_of_ncomp ak
    have := one_le_ncomp kn he
    rw [ncomp_eq_card_comps] at this ⊢
    omega
  have tr : ∀ R, Maximizing H K R → amount H R + 2 ≤ amount H P + (contacts H k g).card := by
    intro R hR
    have htrans := scored_transfer (Q := fun _ => R) h.hp hg ho hb h0 hk
      (by rw [comps_eq_singleton co ak]; simpa using hR.1)
    rw [comps_eq_singleton co ak,sum_singleton] at htrans
    omega
  obtain ⟨R,hR,hpair⟩ := pairs K hsub ck co
  have ht := tr _ hR
  obtain ⟨c,hc,hc'⟩ := twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih
    hsub ck co hR hpair
  have hlink : c < (links H K).card := by
    have ht' := strict_matching h.co hn h.cr {K} (fun _ => c) (singleton_nonempty _)
      (by simpa using And.intro he hsub) (by simp) (by simpa using hc.capacity)
    simpa using ht'
  have hq : (links H K).card + 4 = (H \ K).card := by omega
  have hi : (incidences H K).card + 18 = 3 * (H \ K).card + score H a.1 a.2 := by omega
  have hbnd : ∀ Q, Maximizing H K Q → gap K Q ≤ 2 := by
    intro Q hQ
    rcases (h.ih K hsub ck co Q hQ).1 with hu|⟨hu,hz,_⟩
    · exact hu
    have hloss : amount H R ≤ amount K Q := by
      apply le_trans _ (hQ.2.2 R hR.1)
      unfold amount total
      apply sum_le_sum
      intro z hz
      unfold score
      rw [positions_add hsub.1 (hR.1.1 _ hz).2.1]
      omega
    omega
  have hbound : (links H K).card ≤ 4 := by
    have hgap := hbnd R hR
    have hloss : amount K R ≤ amount H R + (incidences H K).card :=
      score_loss (F := Prod.fst) hsub.1 (fun _ hr => (hR.1.1 _ hr).2.1)
        hR.1.2 (fun _ hr => (hR.1.1 _ hr).support)
    unfold gap excess at hgap
    omega
  refine ⟨hsub,co,?_,hq,hi,hbound,?_,by omega⟩
  · rw [← hI] at hk
    have sub : verts K ⊆ verts H \ a.2 := fun _ hz => mem_sdiff.mpr
      ⟨verts_mono hsub.1 hz,disjoint_left.mp (disjoint_verts_del H _) (verts_mono hk hz)⟩
    apply eq_of_subset_of_card_le sub
    rw [card_sdiff_of_subset ha.support,ha.seven]
    unfold lost at hval
    omega
  intro Q hQ
  have := tr Q hQ
  exact ⟨hbnd _ hQ,by unfold gap excess; omega⟩

theorem TightCut.defect_counts (h : TightCut H K a P) {f : Finset α} {u : α}
    (d : Defect H H a f u) (hk : K ⊆ del H a.2) :
    let j := (del H a.2 \ K).card
    (links H K).card = 3 + j ∧ (incidences H K).card = 4 + 3*j ∧ j ≤ 1 ∧
    ∀ Q, Maximizing H K Q → (1 : ℤ) + j ≤ gap K Q ∧ gap K Q ≤ 2 := by
  intro j
  have he : (H \ del H a.2).card = 7 := by
    rw [d.deleted,card_insert_of_notMem (mem_sdiff.mp d.extra).2,d.valid.six]
  have := card_sdiff_add_card_eq_card (del_subset H a.2)
  have := card_sdiff_add_card_eq_card h.strict.1
  have hj : j + K.card = (del H a.2).card := card_sdiff_add_card_eq_card hk
  have hq := h.links_eq
  have hi := h.pos_eq
  have hb := h.bound
  rw [d.one] at hi
  refine ⟨by omega,by omega,by omega,?_⟩
  intro Q hQ
  obtain ⟨hu,hl⟩ := h.accounting Q hQ
  have loss : amount K Q ≤ amount H Q + (incidences H K).card :=
    score_loss (F := Prod.fst) h.strict.1 (fun _ hr => (hQ.1.1 _ hr).2.1)
      hQ.1.2 (fun _ hr => (hQ.1.1 _ hr).support)
  exact ⟨by omega,hu⟩

/-- The chosen charges have at most one missing position in the
defective case, and none if a redundant edge was deleted. -/
theorem TightCut.charged (h : TightCut H K a P) (hQ : Maximizing H K Q) :
    ∃ D : Occ α → Finset (Position α),
      (Q : Set (Occ α)).PairwiseDisjoint D ∧
      (∀ b ∈ Q, D b ⊆ positions (H \ K) b.2 ∧ (D b).card ≤ score K b.1 b.2) ∧
      (Q.biUnion D ⊆ incidences H K) ∧
      ((links H K).card : ℤ) + (incidences H K \ Q.biUnion D).card ≤ gap K Q + 2 := by
  obtain ⟨D,hdis,hD⟩ := Packing.charges (F := Prod.fst) h.strict.1
    (fun a ha => (hQ.1.1 _ ha).2.1) hQ.1.2
  have hsub : Q.biUnion D ⊆ incidences H K := by
    intro p h
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp h
    exact positions_subset _ ((hQ.1.1 _ ha).support) ((hD _ ha).1 hp)
  have hsum : amount H Q + (Q.biUnion D).card = amount K Q := by
    unfold amount total
    rw [card_biUnion hdis, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (hD a ha).2
  have := card_sdiff_add_card_eq_card hsub
  have := (h.accounting Q hQ).2
  exact ⟨D,hdis,fun b hb => ⟨(hD b hb).1,by have := (hD b hb).2; omega⟩,hsub,by omega⟩

end JSP621.Score
