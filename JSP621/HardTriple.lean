module
public import JSP621.ChargedPlus
/-! Extraction of a triple on the actual incident edges. At least two
of its three labels must be hard prescriptions in defective blocks. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)}
  {p q r : Position α} {x y z : α}

structure FailedThree (K : System α) (Q : Finset (Occ α)) (a b c : Occ α) (x y z : α) : Prop where
  st : Step K K Q
  eq : gap K Q = 1
  ha : a ∈ Q
  hb : b ∈ Q
  hc : c ∈ Q
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  atA : x ∈ a.2
  atB : y ∈ b.2
  atC : z ∈ c.2
  bad : ¬ CanPrescribe K {x,y,z}

theorem FailedThree.rotate (s : FailedThree K Q a b c x y z) :
    FailedThree K Q b c a y z x :=
  ⟨s.st,s.eq,s.hb,s.hc,s.ha,s.bc,s.ab.symm,s.ac.symm,s.atB,s.atC,s.atA,
    by rw [pair_comm z x,insert_comm y x]; exact s.bad⟩

theorem FailedThree.flip (s : FailedThree K Q a b c x y z) :
    FailedThree K Q b a c y x z :=
  ⟨s.st,s.eq,s.hb,s.ha,s.hc,s.ab.symm,s.bc,s.ac,s.atB,s.atA,s.atC,
    by rw [insert_comm y x]; exact s.bad⟩

theorem FailedThree.scarce (s : FailedThree K Q a b c x y z)
    (ra : Ready K a x) (rb : Ready K b y) : False := by
  have hp := s.st.hp
  have vc := hp.1.1 _ s.hc
  apply s.bad
  refine s.st.two_ready s.eq.ge (hp.1.1 _ s.ha) (hp.1.1 _ s.hb)
    (hp.1.2 s.ha s.hb s.ab) (hp.2.1 _ s.ha) (hp.2.1 _ s.hb) ra rb
    (mem_sdiff.mpr ⟨vc.support s.atC,?_⟩) (vc.degree s.atC)
  exact fun h => (mem_union.mp h).elim (disjoint_right.mp (hp.1.2 s.ha s.hc s.ac) s.atC)
    (disjoint_right.mp (hp.1.2 s.hb s.hc s.bc) s.atC)

def ChargedThree (Q : Finset (Occ α)) (D : Occ α → Finset (Position α)) : Prop :=
  ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q, ∃ p ∈ D b, ∃ q ∈ D c, ∃ r ∈ D d,
    b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1

theorem ThreeBoundary.mixed_without_charged (h : ThreeBoundary H K a P Q D)
    (no : ¬ ChargedThree Q D) : MixedCharges K Q D := by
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
    have conf : ∀ t ∈ incidences H K, t.1 = r.1 → t ∈ D b ∨ t ∈ D c := by
      intro t ht htr
      obtain ⟨d,hd,htd⟩ := mem_biUnion.mp (h.paid.symm ▸ ht : t ∈ Q.biUnion D)
      by_cases hbd : b = d
      · exact Or.inl (hbd.symm ▸ htd)
      by_cases hcd : c = d
      · exact Or.inr (hcd.symm ▸ htd)
      exact (no ⟨b,hb,c,hc,d,hd,p,hp,q,hq,t,htd,hbc,hbd,hcd,hpq,
        by rw [hpf,htr];exact hf.1,by rw [hqg,htr];exact hg.1⟩).elim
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

def HardThree (K : System α) (Q : Finset (Occ α)) (D : Occ α → Finset (Position α)) : Prop :=
  ∃ b c d p q r, p ∈ D b ∧ q ∈ D c ∧ r ∈ D d ∧
    p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1 ∧
    FailedThree K Q b c d p.2 q.2 r.2 ∧ ¬ Ready K b p.2 ∧ ¬ Ready K c q.2

theorem ThreeBoundary.hard_three (h : ThreeBoundary H K a P Q D)
    (ch : ChargedThree Q D) : HardThree K Q D := by
  obtain ⟨b,hb,c,hc,d,hd,p,hp,q,hq,r,hr,bc,bd,cd,pq,pr,qr⟩ := ch
  have s : FailedThree K Q b c d p.2 q.2 r.2 := by
    refine ⟨h.st.restrict_step h.cut.strict h.cr h.cut.co h.chosen,h.eqK,hb,hc,hd,
      bc,bd,cd,(h.position hb hp).1,(h.position hc hq).1,(h.position hd hr).1,?_⟩
    exact h.no_triple (h.paid ▸ mem_biUnion.mpr ⟨b,hb,hp⟩)
      (h.paid ▸ mem_biUnion.mpr ⟨c,hc,hq⟩) (h.paid ▸ mem_biUnion.mpr ⟨d,hd,hr⟩) pq pr qr
  by_cases ea : Ready K b p.2
  · exact ⟨c,d,b,q,r,p,hq,hr,hp,qr,pq.symm,pr.symm,s.rotate,s.scarce ea,
      fun e => s.rotate.rotate.scarce e ea⟩
  by_cases eb : Ready K c q.2
  · exact ⟨d,b,c,r,p,q,hr,hp,hq,pr.symm,qr.symm,pq,s.rotate.rotate,s.rotate.scarce eb,ea⟩
  exact ⟨b,c,d,p,q,r,hp,hq,hr,pq,pr,qr,s,ea,eb⟩

theorem FirstQ.positive_hard (h : FirstQ H) (n : ¬ Blank H) :
    ∃ B ⊆ H, ∃ K a P Q D, ThreeBoundary B K a P Q D ∧ HardThree K Q D := by
  obtain ⟨B,s,K,a,P,Q,D,bound,_⟩ := h.positive_triple n
  refine ⟨B,s,K,a,P,Q,D,bound,bound.hard_three ?_⟩
  by_contra no
  obtain ⟨b,f,m⟩ := bound.geometry (bound.mixed_without_charged no)
  exact m.impossible h s
end JSP621.Score
