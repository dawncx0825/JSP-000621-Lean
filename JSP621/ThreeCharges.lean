module
public import JSP621.ThreeBoundary
public import JSP621.RawPairs

/-! The two remaining patterns in the three-link case.
Either there are three different charged blocks whose prescribed triple
is impossible, or the two singleton requirements lie on one intact
block and all charges on the last link lie on defective blocks. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)}
  {p q r : Position α}

theorem ThreeBoundary.position (h : ThreeBoundary H K a P Q D) (hb : b ∈ Q) (hp : p ∈ D b) :
    p.2 ∈ b.2 ∧ p.2 ∈ p.1 ∧ p.1 ∈ links H K := by
  have hm := mem_inter.mp (mem_sigma.mp ((h.pay _ hb).1 hp)).2
  rw [link_positions,← h.paid]
  exact ⟨hm.2,hm.1,mem_image_of_mem _ (mem_biUnion.mpr ⟨b,hb,hp⟩)⟩

theorem ThreeBoundary.no_triple (h : ThreeBoundary H K a P Q D)
    (hp : p ∈ incidences H K) (hq : q ∈ incidences H K) (hr : r ∈ incidences H K)
    (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1) :
    ¬ CanPrescribe K {p.2,q.2,r.2} := by
  have sub : ({p.1,q.1,r.1} : System α) ⊆ links H K := by
    rw [link_positions]
    exact insert_subset (mem_image_of_mem _ hp) (insert_subset (mem_image_of_mem _ hq)
      (singleton_subset_iff.mpr (mem_image_of_mem _ hr)))
  have eq := eq_of_subset_of_card_le sub (by rw [h.three,card_insert_of_notMem
    (by simp [hpq,hpr]),card_pair hqr])
  rintro ⟨T,ht,hm⟩
  apply not_all_links h.st h.cut.strict h.cut.co.1 ht
  intro f hf
  rw [← eq,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hm (by simp)⟩⟩
  · exact ⟨q.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hq).2).1,hm (by simp)⟩⟩
  exact ⟨r.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hr).2).1,hm (by simp)⟩⟩

theorem ThreeBoundary.no_intact_pair (h : ThreeBoundary H K a P Q D)
    (hb : b ∈ Q) (hc : c ∈ Q) (ne : b ≠ c)
    (hp : p ∈ D b) (hq : q ∈ D c) (hpq : p.1 ≠ q.1)
    (sb : score K b.1 b.2 = 2) (sc : score K c.1 c.2 = 2) : False := by
  have hp' : p ∈ incidences H K := h.paid ▸ mem_biUnion.mpr ⟨b,hb,hp⟩
  have hq' : q ∈ incidences H K := h.paid ▸ mem_biUnion.mpr ⟨c,hc,hq⟩
  have sx : ({p.1,q.1} : System α) ⊆ links H K :=
    insert_subset (h.position hb hp).2.2 (singleton_subset_iff.mpr (h.position hc hq).2.2)
  have hs : ¬ links H K ⊆ ({p.1,q.1} : System α) := by
    intro he
    have := card_le_card he
    rw [h.three,card_pair hpq] at this
    omega
  obtain ⟨e,he⟩ := sdiff_nonempty.mpr hs
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  rw [link_positions] at he
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  have hpr : p.1 ≠ r.1 := fun he => hn (by simp [he])
  have hqr : q.1 ≠ r.1 := fun he => hn (by simp [he])
  have st := h.st.restrict_step h.cut.strict h.cr h.cut.co h.chosen
  have pairs := h.pairs.sub h.cut.strict.1
  have hx := (h.position hb hp).1
  have hy := (h.position hc hq).1
  have vb := st.hp.1.1 b hb
  have vc := st.hp.1.1 c hc
  have dis : Disjoint b.2 c.2 := st.hp.1.2 hb hc ne
  apply h.no_triple hp' hq' hr hpq hpr hqr
  by_cases hm : r.2 ∈ b.2 ∪ c.2
  · rcases mem_union.mp hm with hm|hm
    · rw [pair_comm q.2 r.2]
      exact st.two_one pairs h.eqK.ge vb vc dis sb sc hx hm hy
    rw [insert_comm p.2 q.2,pair_comm p.2 r.2]
    exact st.two_one pairs h.eqK.ge vc vb dis.symm sc sb hy hm hx
  have hz := point_mem hr
  rw [← h.paid] at hr
  obtain ⟨d,hd,hrd⟩ := mem_biUnion.mp hr
  have := (st.hp.1.1 d hd).degree (h.position hd hrd).1
  have := h.eqK
  exact st.twin_plus pairs (by omega) vb vc dis sb sc hx hy (mem_sdiff.mpr ⟨hz,hm⟩) (by omega)

/-- If the three-block assertion holds, all charges outside an intact
block must use the very same third link. -/
def MixedCharges (K : System α) (Q : Finset (Occ α)) (D : Occ α → Finset (Position α)) : Prop :=
  ∃ b ∈ Q, ∃ p ∈ D b, ∃ q ∈ D b, p.1 ≠ q.1 ∧ score K b.1 b.2 = 2 ∧
    ∃ f, f ≠ p.1 ∧ f ≠ q.1 ∧ ∀ c ∈ Q, c ≠ b → ∀ r ∈ D c, r.1 = f ∧ score K c.1 c.2 = 1

theorem ThreeBoundary.intact_of_two (h : ThreeBoundary H K a P Q D) (hb : b ∈ Q)
    (hp : p ∈ D b) (hq : q ∈ D b) (ne : p ≠ q) : score K b.1 b.2 = 2 := by
  have hsub := insert_subset hp (singleton_subset_iff.mpr hq)
  have := (card_le_card hsub).trans (h.pay _ hb).2
  rw [card_pair ne] at this
  exact le_antisymm (Nat.sub_le _ _) this

theorem ThreeBoundary.mixed (h : ThreeBoundary H K a P Q D)
    (triples : ThreeBlocks K Q Prod.snd) : MixedCharges K Q D := by
  have hdup : ∃ r ∈ incidences H K, ∃ s ∈ incidences H K, r.1 = s.1 ∧ r ≠ s := by
    by_contra! hn
    have hm : Set.InjOn Sigma.fst ↑(incidences H K) := fun _ hr _ hs he => hn _ hr _ hs he
    have hc := h.three
    rw [link_positions,card_image_of_injOn hm] at hc
    have := h.three
    have := h.cut.pos_eq
    have := h.cut.links_eq
    have := h.pos
    omega
  obtain ⟨r,hr,s,hs,hrs,ne⟩ := hdup
  have hm : r.1 ∈ links H K := by rw [link_positions]; exact mem_image_of_mem _ hr
  obtain ⟨f,g,hfg,he⟩ := card_eq_two.mp (show ((links H K).erase r.1).card = 2 by
    rw [card_erase_of_mem hm,h.three])
  have hf := mem_erase.mp (show f ∈ (links H K).erase r.1 by rw [he];simp)
  have hg := mem_erase.mp (show g ∈ (links H K).erase r.1 by rw [he];simp)
  have same : ∀ b ∈ Q, ∀ p ∈ D b, p.1 = f → ∀ c ∈ Q, ∀ q ∈ D c, q.1 = g → b = c := by
    intro b hb p hp hpf c hc q hq hqg
    by_contra hbc
    have hpq : p.1 ≠ q.1 := by rwa [hpf,hqg]
    have hp' : p ∈ incidences H K := h.paid ▸ mem_biUnion.mpr ⟨b,hb,hp⟩
    have hq' : q ∈ incidences H K := h.paid ▸ mem_biUnion.mpr ⟨c,hc,hq⟩
    have conf : ∀ t ∈ incidences H K, t.1 = r.1 → t ∈ D b ∨ t ∈ D c := by
      intro t ht htr
      obtain ⟨d,hd,htd⟩ := mem_biUnion.mp (h.paid.symm ▸ ht : t ∈ Q.biUnion D)
      by_cases hbd : b = d
      · exact Or.inl (hbd.symm ▸ htd)
      by_cases hcd : c = d
      · exact Or.inr (hcd.symm ▸ htd)
      exact (h.no_triple hp' hq' ht hpq (by rw [hpf,htr];exact hf.1) (by rw [hqg,htr];exact hg.1)
        (triples _ hb _ hc _ hd hbc hbd hcd _ (h.position hb hp).1 _ (h.position hc hq).1 _
          (h.position hd htd).1)).elim
    have hsize : ({p,q,r,s} : Finset (Position α)) ⊆ D b ∪ D c :=
      insert_subset (mem_union_left _ hp) (insert_subset (mem_union_right _ hq)
        (insert_subset (mem_union.mpr (conf _ hr rfl)) (singleton_subset_iff.mpr
          (mem_union.mpr (conf _ hs hrs.symm)))))
    have pn : p ≠ q := fun h => hpq (h ▸ rfl)
    have pr : p ≠ r := fun h => hf.1 (hpf.symm.trans (h ▸ rfl))
    have ps : p ≠ s := fun h => hf.1 (hpf.symm.trans ((congrArg Sigma.fst h).trans hrs.symm))
    have qr : q ≠ r := fun h => hg.1 (hqg.symm.trans (h ▸ rfl))
    have qs : q ≠ s := fun h => hg.1 (hqg.symm.trans ((congrArg Sigma.fst h).trans hrs.symm))
    have hh := (card_le_card hsize).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp [pn,pr,ps]),card_insert_of_notMem (by simp [qr,qs]),
      card_pair ne] at hh
    have hbnd := (h.pay _ hb).2
    have hcnd := (h.pay _ hc).2
    have b2 : score K b.1 b.2 ≤ 2 := Nat.sub_le _ _
    have c2 : score K c.1 c.2 ≤ 2 := Nat.sub_le _ _
    exact h.no_intact_pair hb hc hbc hp hq hpq (by omega) (by omega)
  have pick : ∀ e ∈ links H K, ∃ b ∈ Q, ∃ p ∈ D b, p.1 = e := by
    intro e he
    rw [link_positions,← h.paid] at he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hp
    exact ⟨b,hb,p,hp,rfl⟩
  obtain ⟨b,hb,p,hp,hpf⟩ := pick _ hf.2
  obtain ⟨c,hc,q,hq,hqg⟩ := pick _ hg.2
  have hbc := same b hb p hp hpf c hc q hq hqg
  subst c
  have hpq : p.1 ≠ q.1 := by rwa [hpf,hqg]
  have sb := h.intact_of_two hb hp hq (fun h => hpq (h ▸ rfl))
  refine ⟨b,hb,p,hp,q,hq,hpq,sb,r.1,by rw [hpf];exact Ne.symm hf.1,
    by rw [hqg];exact Ne.symm hg.1,?_⟩
  intro c hc hcb t ht
  have htr : t.1 = r.1 := by
    by_contra hne
    have hh := mem_erase.mpr ⟨hne,(h.position hc ht).2.2⟩
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with hh|hh
    · exact hcb (same _ hc _ ht hh _ hb _ hq hqg)
    exact hcb (same _ hb _ hp hpf _ hc _ ht hh).symm
  have hn := h.no_intact_pair hb hc (Ne.symm hcb) hp ht (by rw [hpf,htr];exact hf.1) sb
  have hne : score K c.1 c.2 ≠ 2 := hn
  have hpos : 0 < score K c.1 c.2 := h.chosen.2.1 _ hc
  have : score K c.1 c.2 ≤ 2 := Nat.sub_le _ _
  exact ⟨htr,by omega⟩

theorem Step.pairs_zero (h : Step H H P) : PairsZero H := by
  intro C sc cc co Q hq eq
  have st : Step C H Q :=
    ⟨h.ha.mono sc.1,co,cc,fun D ds => h.ih D (lt_trans ds sc),hq⟩
  exact st.raw_pairs eq.ge

/-- No assumptions on any subproblem outside FirstQ are used here.
The host B may be strictly smaller than H due to four-link descent. -/
theorem FirstQ.positive_split (h : FirstQ H) (n : ¬ Blank H) :
    ∃ B ⊆ H, ∃ K a P Q D, ThreeBoundary B K a P Q D ∧
      (¬ ThreeBlocks K Q Prod.snd ∨ MixedCharges K Q D) := by
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have st := h.step hp
  obtain ⟨B,s,K,a,R,Q,D,hb⟩ := h.positive_boundary st.pairs st.pairs_zero n
  exact ⟨B,s,K,a,R,Q,D,hb,or_iff_not_imp_left.mpr (fun t => hb.mixed (not_not.mp t))⟩

end JSP621.Score
