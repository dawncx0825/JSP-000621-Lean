module
public import JSP621.IntactKeep

/-!
Four points in disjoint intact blocks: one chosen block supplies only
one point, and none supplies more than two. Remove the singly used block.
For the last step one needs the exterior itself to be critical.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b c : Occ α} {P Q : Finset (Occ α)}
  {x y z : α}

theorem Step.two_one (h : Step H H P) (pairs : PairOK H) (he : 1 ≤ gap H P)
    (ha : Valid H H a) (hb : Valid H H b) (dis : Disjoint a.2 b.2)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    (hx : x ∈ a.2) (hy : y ∈ a.2) (hz : z ∈ b.2) :
    CanPrescribe H {x,y,z} := by
  obtain ⟨u,hu,U,hU,hxU,hyU,htr⟩ := ha.pair hx hy
  have h0 : 0 ≤ gap H P := by omega
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  have hn := h.ha.edges_nonempty
  have hdu := intact_end_degree unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih
    ((nonnegative_iff h.hp).mpr h0) ha sa hu
  have hu' := ha.end_away hb dis h3 sb hu
  obtain ⟨T,hT,huT⟩ := h.twin_available pairs h0 ha hb dis sa sb hu' (by omega)
  obtain ⟨V,hV,hzV,hv⟩ := hb.single hz
  have hl := twin_lower unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 h.ih h.hp h0 ha hb dis sa sb
  have hut := isTransversal_mono (insert_subset (mem_union_right U huT) subset_union_left) htr
  refine ⟨_,twin_complete ha hb sa sb hl hT hU hV hut hv,?_⟩
  simp [insert_subset_iff,hxU,hyU,hzV]

theorem Step.three_intact (h : Step H H P) (pairs : PairOK H) (he : 1 ≤ gap H P)
    (hq : Family H H Q) (full : ∀ a ∈ Q, score H a.1 a.2 = 2)
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (diff : ¬ (a = b ∧ a = c))
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hz : z ∈ c.2) :
    CanPrescribe H {x,y,z} := by
  by_cases hab : a = b
  · subst b
    exact h.two_one pairs he (hq.1 _ ha) (hq.1 _ hc) (hq.2 ha hc (fun h => diff ⟨rfl,h⟩))
      (full _ ha) (full _ hc) hx hy hz
  by_cases hac : a = c
  · subst c
    rw [pair_comm y z]
    exact h.two_one pairs he (hq.1 _ ha) (hq.1 _ hb) (hq.2 ha hb hab)
      (full _ ha) (full _ hb) hx hz hy
  by_cases hbc : b = c
  · subst c
    rw [insert_comm x y,pair_comm x z]
    exact h.two_one pairs he (hq.1 _ hb) (hq.1 _ ha) (hq.2 hb ha (Ne.symm hab))
      (full _ hb) (full _ ha) hy hz hx
  have hd : Disjoint (a.2 ∪ b.2) c.2 :=
    disjoint_union_left.mpr ⟨hq.2 ha hc hac,hq.2 hb hc hbc⟩
  have vc := hq.1 _ hc
  have := vc.degree hz
  exact h.twin_plus pairs (by omega) (hq.1 _ ha) (hq.1 _ hb) (hq.2 ha hb hab)
    (full _ ha) (full _ hb) hx hy
    (mem_sdiff.mpr ⟨vc.support hz,fun hm => disjoint_left.mp hd hm hz⟩) (by omega)

theorem Step.four_intact {d : Occ α} (h : Step H H P) (pairs : PairOK H) (pz : PairsZero H)
    (eq : gap H P = 2) (hkrit : Critical (del H d.2)) (hq : Family H H Q) (full : ∀ a ∈ Q, score H a.1 a.2 = 2)
    {t : α} (hd : d ∈ Q) (ht : t ∈ d.2)
    (ha : a ∈ Q.erase d) (hb : b ∈ Q.erase d) (hc : c ∈ Q.erase d)
    (diff : ¬ (a = b ∧ a = c)) (hx : x ∈ a.2) (hy : y ∈ b.2) (hz : z ∈ c.2) :
    CanPrescribe H {t,x,y,z} := by
  have vd := hq.1 _ hd
  have sd := full _ hd
  let K := del H d.2
  have hk : K ⊆ del H d.2 := Subset.refl _
  have tk : tau K = tau (del H d.2) := rfl
  have ck : Critical K := hkrit
  have cut := h.scored_cut pairs eq vd (by omega) hk ck tk
  obtain ⟨R,hR⟩ := exists_maximizing H K
  have he := cut.positive h pz ck hR
  have st := h.restrict_step cut.strict ck cut.co hR
  have keep : ∀ b ∈ Q.erase d, Valid K K b ∧ score K b.1 b.2 = 2 := by
    intro b hbe
    obtain ⟨nb,hb⟩ := mem_erase.mp hbe
    exact h.keep_intact eq vd (hq.1 _ hb) (hq.2 hd hb nb.symm) sd (full _ hb) hk tk
  have fm : Family K K (Q.erase d) :=
    ⟨fun _ hb => (keep _ hb).1,fun _ hu _ hv hn =>
      hq.2 (mem_of_mem_erase hu) (mem_of_mem_erase hv) hn⟩
  obtain ⟨T,hT,hts⟩ := st.three_intact (pairs.sub cut.strict.1) he fm
    (fun _ hb => (keep _ hb).2) ha hb hc diff hx hy hz
  have htr : IsTransversal (del H d.2) T := hT.1
  obtain ⟨U,hU,htU,hu⟩ := vd.single ht
  have hhit : IsTransversal H (U ∪ T) := by
    intro e he
    by_cases hb : Disjoint e d.2
    · exact isTransversal_mono subset_union_right htr _ (mem_filter.mpr ⟨he,hb⟩)
    exact isTransversal_mono subset_union_left hu _ ((vd.intact_iff sd he).mpr hb)
  have hd' : tau H = tau K + 3 := by
    rw [tk]
    obtain ⟨_,hb,k,g,hg,hE,hI⟩ := vd
    rw [hE] at hb
    rw [hI]
    rw [hE,hI] at sd
    change 2 - (contacts H k g).card = 2 at sd
    exact Block.drop h.cr h.ha.edges_nonempty hg hb (by omega)
  refine ⟨_,⟨hhit,le_antisymm ?_ (tau_le_card hhit)⟩,
    insert_subset (mem_union_left _ htU) (hts.trans subset_union_right)⟩
  have := card_union_le U T
  have := hT.2
  omega

end JSP621.Score
