module
public import JSP621.FourIntact

/-!
Four links after a tight deletion. Use one representative of each link.
If no block supplies a single representative then every used block is
already full, so any as yet unused position supplies the desired singleton.
This argument covers both seven and eight restored positions.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a : Occ α} {P Q : Finset (Occ α)}

theorem singleton_source {D : Occ α → Finset (Position α)}
    (hd : ∀ d ∈ Q, (D d).card ≤ 2) (hs : Q.biUnion D = incidences H K)
    (hi : (links H K).card < (incidences H K).card) :
    ∃ d ∈ Q, ∃ p ∈ D d, ∀ f ∈ links H K, f ≠ p.1 →
      ∃ b ∈ Q.erase d, ∃ r ∈ D b, r.1 = f := by
  classical
  have hp : ∀ f ∈ links H K, ∃ p ∈ incidences H K, p.1 = f := by
    rw [link_positions]
    exact fun _ h => mem_image.mp h
  obtain ⟨p₀,_⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hi)
  let : Nonempty (Position α) := ⟨p₀⟩
  choose! F hF using hp
  let S := (links H K).image F
  have hS : S.card < (incidences H K).card := lt_of_le_of_lt card_image_le hi
  have hchoice : ∃ d ∈ Q, ∃ p ∈ D d, ∀ r ∈ S, r ∈ D d → r = p := by
    by_cases hu : ∃ d ∈ Q, (S ∩ D d).card = 1
    · obtain ⟨d,hd,h1⟩ := hu
      obtain ⟨p,hp⟩ := card_eq_one.mp h1
      have hm : p ∈ S ∩ D d := by rw [hp]; simp
      exact ⟨d,hd,p,(mem_inter.mp hm).2,fun r hr hr' =>
        mem_singleton.mp (hp ▸ (mem_inter.mpr ⟨hr,hr'⟩ : r ∈ S ∩ D d))⟩
    obtain ⟨p,hp⟩ := sdiff_nonempty.mpr
      (show ¬ incidences H K ⊆ S from fun h => hS.not_ge (card_le_card h))
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    rw [← hs] at hp
    obtain ⟨d,hq,hm⟩ := mem_biUnion.mp hp
    refine ⟨d,hq,p,hm,fun r hr hr' => ?_⟩
    have hsub : S ∩ D d ⊂ D d :=
      ⟨inter_subset_right,fun h => hn (mem_inter.mp (h hm)).1⟩
    have := card_lt_card hsub
    have := hd d hq
    have := card_pos.mpr ⟨r,mem_inter.mpr ⟨hr,hr'⟩⟩
    exact (hu ⟨d,hq,by omega⟩).elim
  obtain ⟨d,hq,p,hp,hu⟩ := hchoice
  refine ⟨d,hq,p,hp,?_⟩
  intro f hf hn
  obtain ⟨hr,he⟩ := hF f hf
  rw [← hs] at hr
  obtain ⟨b,hb,hr⟩ := mem_biUnion.mp hr
  refine ⟨b,mem_erase.mpr ⟨?_,hb⟩,F f,hr,he⟩
  rintro rfl
  exact hn (he.symm.trans (congrArg Sigma.fst (hu _ (mem_image_of_mem _ hf) hr)))

theorem no_three_in_two {D : Occ α → Finset (Position α)}
    (hd : ∀ d ∈ Q, (D d).card ≤ 2)
    {a b c : Occ α} (ha : a ∈ Q) {p q r : Position α}
    (hp : p ∈ D a) (hq : q ∈ D b) (hr : r ∈ D c)
    (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1) :
    ¬ (a = b ∧ a = c) := by
  rintro ⟨rfl,rfl⟩
  have h : ({p,q,r} : Finset (Position α)) ⊆ D a :=
    insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have hc := (card_le_card h).trans (hd a ha)
  have h1 : p ≠ q := fun h => hpq (h ▸ rfl)
  have h2 : p ≠ r := fun h => hpr (h ▸ rfl)
  have h3 : q ≠ r := fun h => hqr (h ▸ rfl)
  rw [card_insert_of_notMem (by simp [h1,h2]),card_pair h3] at hc
  omega

theorem TightCut.four_links (h : TightCut H K a P) (st : Step H H P)
    (pairs : PairOK H) (pz : PairsZero H) (ck : Critical K) (hq : Maximizing H K Q)
    (hl : (links H K).card = 4)
    (kept : ∀ d ∈ Q, Critical (del K d.2)) : False := by
  obtain ⟨D,_,hD,hs,hu⟩ := h.charged hq
  have := (h.accounting Q hq).1
  have eq : gap K Q = 2 := by omega
  have hfix := (st.ih K h.strict ck h.co Q hq).2 eq
  have full : Q.biUnion D = incidences H K :=
    Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have hi := h.pos_eq
  have := h.links_eq
  have hd : ∀ d ∈ Q, (D d).card ≤ 2 := fun _ ht => (hD _ ht).2.trans (Nat.sub_le _ _)
  obtain ⟨d,hqD,p,hpd,choose⟩ := singleton_source hd full (by omega)
  have mem : ∀ b ∈ Q, ∀ p ∈ D b, p.2 ∈ b.2 ∧ p.2 ∈ p.1 := by
    intro b hb p hp
    exact (mem_inter.mp (mem_sigma.mp ((hD b hb).1 hp)).2).symm
  have he : p.1 ∈ links H K := by
    rw [link_positions,← full]
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨d,hqD,hpd⟩)
  have hs3 : ((links H K).erase p.1).card = 3 := by rw [card_erase_of_mem he,hl]
  obtain ⟨i,j,k,hij,hik,hjk,heq⟩ := card_eq_three.mp hs3
  have sel : ∀ f ∈ ({i,j,k} : System α), ∃ b ∈ Q.erase d, ∃ r ∈ D b, r.1 = f := by
    rw [← heq]
    exact fun f hf => choose f (mem_erase.mp hf).2 (mem_erase.mp hf).1
  obtain ⟨b,hb,r,hr,rfl⟩ := sel i (by simp)
  obtain ⟨c,hc,t,ht,rfl⟩ := sel j (by simp)
  obtain ⟨l,hl',s,hs',rfl⟩ := sel k (by simp)
  have hne := no_three_in_two hd (mem_of_mem_erase hb) hr ht hs' hij hik hjk
  have st' := st.restrict_step h.strict ck h.co hq
  obtain ⟨U,hU,hmem⟩ := st'.four_intact (pairs.sub h.strict.1) (pz.sub h.strict.1)
    eq (kept d hqD) st'.hp.1 hfix hqD (mem d hqD p hpd).1 hb hc hl' hne
    (mem _ (mem_of_mem_erase hb) _ hr).1 (mem _ (mem_of_mem_erase hc) _ ht).1
    (mem _ (mem_of_mem_erase hl') _ hs').1
  apply not_all_links st h.strict h.co.1 hU
  intro e hm
  by_cases he : e = p.1
  · subst e
    exact ⟨p.2,mem_inter.mpr ⟨(mem d hqD p hpd).2,hmem (by simp)⟩⟩
  have h3 := mem_erase.mpr ⟨he,hm⟩
  rw [heq,mem_insert,mem_insert,mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl
  · exact ⟨r.2,mem_inter.mpr ⟨(mem _ (mem_of_mem_erase hb) _ hr).2,hmem (by simp)⟩⟩
  · exact ⟨t.2,mem_inter.mpr ⟨(mem _ (mem_of_mem_erase hc) _ ht).2,hmem (by simp)⟩⟩
  exact ⟨s.2,mem_inter.mpr ⟨(mem _ (mem_of_mem_erase hl') _ hs').2,hmem (by simp)⟩⟩

end JSP621.Score
