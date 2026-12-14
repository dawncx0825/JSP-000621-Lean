module
public import JSP621.TwinSharp

/-! Three links at a tight deletion. Two charges on different links
and different intact blocks are enough, since any third point can be
prescribed at excess two. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {a b : Occ α} {P Q : Finset (Occ α)}

theorem Step.two_arbitrary (h : Step H H P) (pairs : PairOK H) (eq : gap H P = 2)
    (hq : Family H H Q) (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b)
    (sa : score H a.1 a.2 = 2) (sb : score H b.1 b.2 = 2)
    {x y z : α} (hx : x ∈ a.2) (hy : y ∈ b.2) (hz : z ∈ verts H) :
    CanPrescribe H {x,y,z} := by
  have h21 := twin_two_one unitCost (fun _ _ => le_rfl) h.co h.ha.edges_nonempty h.cr
    (fun _ hh => (h.ha.1.card3 _ hh).le) h.ih h.hp eq.ge hq
  by_cases hz' : z ∈ a.2 ∪ b.2
  · rcases mem_union.mp hz' with hz'|hz'
    · rw [pair_comm y z]
      exact h21 a ha b hb ne sa sb x hx z hz' y hy
    rw [insert_comm x y, pair_comm x z]
    exact h21 b hb a ha ne.symm sb sa y hy z hz' x hx
  have := one_le_deg hz
  exact h.twin_plus pairs (by omega) (hq.1 _ ha) (hq.1 _ hb)
    (hq.2 ha hb ne) sa sb hx hy (mem_sdiff.mpr ⟨hz,hz'⟩) (by omega)

theorem link_positions (H K : System α) :
    links H K = (incidences H K).image Sigma.fst := by
  ext e
  constructor
  · intro he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨he,hx⟩,rfl⟩
  intro he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨(mem_sigma.mp hp).1,p.2,(mem_sigma.mp hp).2⟩

theorem two_charges {D : Occ α → Finset (Position α)}
    (hD : ∀ b ∈ Q, (D b).card ≤ 2) (_hs : Q.biUnion D ⊆ incidences H K)
    (hsize : 3 ≤ (Q.biUnion D).card)
    (hq : 2 + (incidences H K \ Q.biUnion D).card ≤ (links H K).card) :
    ∃ a ∈ Q, ∃ p ∈ D a, ∃ b ∈ Q, ∃ q ∈ D b, a ≠ b ∧ p.1 ≠ q.1 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Q.biUnion D).card by omega)
  obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
  have hn : ¬ Q.biUnion D ⊆ D a := fun h =>
    (show ¬ 3 ≤ 2 by decide) (hsize.trans ((card_le_card h).trans (hD a ha)))
  obtain ⟨q,hq'⟩ := sdiff_nonempty.mpr hn
  obtain ⟨hq',hqa⟩ := mem_sdiff.mp hq'
  obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp hq'
  have hab : a ≠ b := fun e => hqa (e.symm ▸ hqb)
  by_cases he : p.1 = q.1
  · have hmix : ∃ r ∈ Q.biUnion D, r.1 ≠ p.1 := by
      by_contra! hall
      have hsub : links H K ⊆ insert p.1 ((incidences H K \ Q.biUnion D).image Sigma.fst) := by
        rw [link_positions]
        intro e hm
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
        by_cases hd : r ∈ Q.biUnion D
        · exact mem_insert.mpr (Or.inl (hall r hd))
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hr,hd⟩))
      have h := (card_le_card hsub).trans (card_insert_le _ _)
      have h' := card_image_le (s := incidences H K \ Q.biUnion D) (f := Sigma.fst)
      omega
    obtain ⟨r,hr,hrp⟩ := hmix
    obtain ⟨c,hc,hrc⟩ := mem_biUnion.mp hr
    by_cases hac : a = c
    · subst c
      exact ⟨a,ha,r,hrc,b,hb,q,hqb,hab,he ▸ hrp⟩
    exact ⟨a,ha,p,hpa,c,hc,r,hrc,hac,Ne.symm hrp⟩
  exact ⟨a,ha,p,hpa,b,hb,q,hqb,hab,he⟩

theorem not_all_links (h : Step H H P) (s : K ⊂ H) (nk : K.Nonempty)
    {T : Finset α} (ht : IsTauSet K T) (htr : IsTransversal (links H K) T) : False := by
  have hcap : HasCapacity H K (links H K).card :=
    fun _ hs _ => ⟨T,ht,fun _ he => htr _ (hs he)⟩
  have hmatch := strict_matching h.co h.ha.edges_nonempty h.cr {K}
    (fun _ => (links H K).card) (singleton_nonempty _)
    (by simpa using And.intro nk s) (by simp) (by simpa using hcap)
  simp at hmatch

theorem three_links_contradiction (h : Step H H P) (s : K ⊂ H) (co : Connected K)
    (hq : (links H K).card = 3)
    {p q : Position α} (hp : p ∈ incidences H K) (hq' : q ∈ incidences H K)
    (ne : p.1 ≠ q.1)
    (joint : ∀ z ∈ verts K, CanPrescribe K {p.2,q.2,z}) : False := by
  have hs : ({p.1,q.1} : System α) ⊆ links H K := by
    rw [link_positions]
    exact insert_subset (mem_image_of_mem _ hp) (singleton_subset_iff.mpr (mem_image_of_mem _ hq'))
  have hc := card_sdiff_add_card_eq_card hs
  rw [card_pair ne] at hc
  obtain ⟨e,he⟩ := card_eq_one.mp (show (links H K \ {p.1,q.1}).card = 1 by omega)
  have hel : e ∈ links H K := (mem_sdiff.mp (he.symm ▸ mem_singleton_self e :
    e ∈ links H K \ {p.1,q.1})).1
  obtain ⟨z,hz⟩ := (mem_filter.mp hel).2
  obtain ⟨T,ht,hm⟩ := joint z (mem_inter.mp hz).2
  apply not_all_links h s co.1 ht
  intro f hf
  by_cases h : f ∈ ({p.1,q.1} : System α)
  · rcases mem_insert.mp h with rfl|heq
    · exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hm (by simp)⟩⟩
    rw [mem_singleton.mp heq]
    exact ⟨q.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hq').2).1,hm (by simp)⟩⟩
  have hf' : f ∈ links H K \ {p.1,q.1} := mem_sdiff.mpr ⟨hf,h⟩
  rw [he] at hf'
  rw [mem_singleton.mp hf']
  exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,hm (by simp)⟩⟩

theorem Maximizing.restrict (hq : Maximizing O K Q) (hs : K ⊆ O) : Maximizing K K Q := by
  refine ⟨⟨fun _ h => ⟨(hq.1.1 _ h).2.1,(hq.1.1 _ h).2⟩,hq.1.2⟩,hq.2.1,?_⟩
  intro R hR
  exact hq.2.2 R ⟨fun _ h => ⟨(hR.1 _ h).2.1.trans hs,(hR.1 _ h).2⟩,hR.2⟩

theorem PairOK.sub (h : PairOK H) (hs : K ⊆ H) : PairOK K := by
  intro C hc cr co
  obtain ⟨R,hR,hp⟩ := h C (lt_of_lt_of_le hc hs) cr co
  have hf : Family K C R := ⟨fun _ h => ⟨(hR.1.1 _ h).2.1.trans hc.1,(hR.1.1 _ h).2⟩,hR.1.2⟩
  exact ⟨R,⟨hf,hR.2.1,fun T hT => hR.2.2 T
    ⟨fun _ h => ⟨(hT.1 _ h).1.trans hs,(hT.1 _ h).2⟩,hT.2⟩⟩,hp⟩

theorem Step.restrict_step (h : Step H H P) (hs : K ⊂ H) (ck : Critical K)
    (co : Connected K) (hq : Maximizing H K Q) : Step K K Q := by
  refine ⟨h.ha.mono hs.1,co,ck,?_,hq.restrict hs.1⟩
  intro D hd cd co'
  exact (ClassRestriction hd.1).mpr ((ClassRestriction (hd.1.trans hs.1)).mp
    (h.ih D (lt_trans hd hs) cd co'))

theorem TightCut.three_links (h : TightCut H K a P) (st : Step H H P)
    (pairs : PairOK H) (ck : Critical K) (hq : Maximizing H K Q)
    (hl : (links H K).card = 3) (pos : 0 < score H a.1 a.2) : gap K Q = 1 := by
  obtain ⟨D,_,hD,hs,hu⟩ := h.charged hq
  have he : 1 ≤ gap K Q := by omega
  have := (h.accounting Q hq).1
  by_contra n
  have heq : gap K Q = 2 := by omega
  have hi := h.pos_eq
  have := h.links_eq
  have := card_sdiff_add_card_eq_card hs
  obtain ⟨b,hb,p,hp,c,hc,q,hq',hbc,ne⟩ := two_charges
    (fun _ ht => (hD _ ht).2.trans (Nat.sub_le _ _)) hs (by omega) (by omega)
  have hfix := (st.ih K h.strict ck h.co Q hq).2 heq
  have st' := st.restrict_step h.strict ck h.co hq
  exact three_links_contradiction st h.strict h.co hl
    (hs (mem_biUnion.mpr ⟨b,hb,hp⟩)) (hs (mem_biUnion.mpr ⟨c,hc,hq'⟩)) ne
    (fun z hz => st'.two_arbitrary (pairs.sub h.strict.1) heq st'.hp.1 hb hc hbc
      (hfix b hb) (hfix c hc) (mem_inter.mp (mem_sigma.mp ((hD _ hb).1 hp)).2).2
      (mem_inter.mp (mem_sigma.mp ((hD _ hc).1 hq')).2).2 hz)

end JSP621.Score
