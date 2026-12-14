module
public import JSP621.MixDrop
public import JSP621.MixClass

/-! The two charges on the extra edge force universal interior
points on distinct defective blocks. Consequently the new edge
is linear, and cannot participate in either forbidden pattern. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K G : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)}
  {f j : Finset α} {x y z t u v w : α}

theorem Defect.hard_closed (d : Defect H H a f u) (cr : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (hz : z ∈ a.2) (bad : ¬ Easy a u z) :
    ∀ e ∈ H, z ∈ e → e ⊆ a.2 := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have hu := d.inside
  have hf := d.extra
  have hhit := d.hit
  have h := d.one
  have nz : z ≠ u := by
    rintro rfl
    obtain ⟨U,hU,huU,hh⟩ := d.valid.single d.inside
    exact bad ⟨U,hU,huU,huU,hh⟩
  have all : ∀ e ∈ H, z ∈ e → e ∈ a.1 := by
    intro e he hze
    by_contra hn
    exact nz (d.unique (mem_sdiff.mpr ⟨he,hn⟩) hze hz).2
  rw [hE] at hb hf all
  rw [hE,hI] at h
  rw [hI] at hu hz
  change 2 - (contacts H k g).card = 1 at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have hni := (defective cr hne hg hb (by omega) hf hi hhit).1
  have hil : i ≠ l := fun h => nz (h ▸ rfl)
  have hbad : ¬ possible k ∅ {i,l} := by
    rintro ⟨S,hS,hsub⟩
    obtain ⟨_,hc,hh⟩ := mem_optima.mp hS
    have h3 : S.card = 3 := hc.trans (by decide)
    apply bad
    refine ⟨S.image g,card_image_le.trans h3.le,mem_image_of_mem _ (hsub (by simp)),
      mem_image_of_mem _ (hsub (by simp)),?_⟩
    rw [hE]
    exact hits_image hh g (by simp) (Subset.refl _)
  have hpair : ({i,l} : Finset ℕ) ∈ interior.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hl),card_pair hil⟩
  obtain ⟨j,hj⟩ := (Block.incompatible k _ hpair hbad).1
  obtain ⟨hj,hju⟩ := mem_inter.mp hj
  have hjl : j = l := mem_singleton.mp ((mem_insert.mp hj).resolve_left (fun h => hni (h ▸ hju)))
  subst j
  have tab : ∀ b : Fin 3, ∀ e ∈ base b, ∀ i ∈ e, i ∈ universal b → e ⊆ interior := by
    decide +kernel
  intro e he hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp (all e he hz)
  obtain ⟨q,hq,eq⟩ := mem_image.mp hz
  have hq' : q = l := hg (label_mem hs hq) (mem_union_right _ hl) eq
  subst q
  rw [hI]
  exact image_mono _ (tab k s hs l hq hju)

structure Shield (K : System α) (Q : Finset (Occ α)) (c : Occ α) (z w : α) : Prop where
  atC : c ∈ Q
  inside : z ∈ c.2
  outside : w ∉ c.2
  stop : ∀ e ∈ K, z ∈ e → e ⊆ c.2
  hard : ∃ j v, Defect K K c j v ∧ ¬ Easy c v z

theorem Shield.contact (s : Shield K Q c z w) : ∃ j v, Defect K K c j v := by
  obtain ⟨j,v,d,_⟩ := s.hard
  exact ⟨j,v,d⟩

theorem MixedEnds.shield (m : MixedEnds H K a b f P Q D)
    (hx : x ∈ verts b.1 \ b.2) (hw : w ∈ verts b.1 \ b.2)
    (avoid : ∀ S, IsTauSet (del K b.2) S → x ∈ S → Disjoint f S)
    (hz : z ∈ f ∩ verts K) : ∃ c, Shield K Q c z w := by
  have st := m.h.st.restrict_step m.h.cut.strict m.h.cr m.h.cut.co m.h.chosen
  obtain ⟨c,hc,ne,sc,hzc⟩ := m.covered z hz
  obtain ⟨j,v,d⟩ := (st.hp.1.1 c hc).defect sc
  have dis := st.hp.1.2 m.hb hc ne.symm
  have vb := st.hp.1.1 b m.hb
  have out := st.mix_outside m.h.eqK.ge vb dis m.full d
  have bad : ¬ Easy c v z := by
    intro easy
    obtain ⟨S,hS,sub⟩ := st.mix_easy m.h.eqK.ge vb dis m.full d hx
      (disjoint_left.mp out hx) easy
    exact disjoint_left.mp (avoid S hS (sub (by simp))) (mem_inter.mp hz).1 (sub (by simp))
  exact ⟨c,hc,hzc,disjoint_left.mp out hw,d.hard_closed st.cr st.ha.edges_nonempty hzc bad,j,v,d,bad⟩

theorem MixedEnds.separate_charges (m : MixedEnds H K a b f P Q D)
    {c' : Occ α} (l : Shield K Q c z w) (r : Shield K Q c' t w)
    (hz : z ∈ f) (ht : t ∈ f) (ne : z ≠ t) : Disjoint c.2 c'.2 := by
  have load : ∀ y ∈ f, y ∈ c.2 → (⟨f,y⟩ : Position α) ∈ D c := by
    intro y hy hy'
    have i : (⟨f,y⟩ : Position α) ∈ incidences H K := mem_sigma.mpr
      ⟨m.extra,mem_inter.mpr ⟨hy,(m.h.chosen.1.1 _ l.atC).support hy'⟩⟩
    rw [← m.h.paid] at i
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp i
    have eq : c = d := by
      by_contra n
      exact disjoint_left.mp (m.h.chosen.1.2 l.atC hd n) hy' (m.h.position hd hi).1
    rwa [eq]
  apply m.h.chosen.1.2 l.atC r.atC
  rintro rfl
  have s := m.h.intact_of_two l.atC (load _ hz l.inside) (load _ ht r.inside)
    (fun e => by cases e; exact ne rfl)
  obtain ⟨_,_,d⟩ := l.contact
  have := d.one
  omega

theorem Shield.ne (l : Shield K Q c z w) : z ≠ w := fun e => l.outside (e ▸ l.inside)

theorem Shield.close {c' : Occ α} (l : Shield K Q c z w) (r : Shield K Q c' t w)
    (dis : Disjoint c.2 c'.2) (cls : ClassQ K) (sub : G ⊆ K)
    : InA (insert {w,z,t} G) ∧ QFree (insert {w,z,t} G) := by
  have nz : z ≠ t := fun h => disjoint_left.mp dis l.inside (h.symm ▸ r.inside)
  have ct : ({w,z,t} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [l.ne.symm,r.ne.symm]),card_pair nz]
  have lin : ∀ e ∈ G, (e ∩ {w,z,t}).card ≤ 1 := by
    intro e he
    by_cases h : z ∈ e
    · have hs := l.stop e (sub he) h
      have sn : e ∩ {w,z,t} ⊆ {z} := by
        intro x hx0
        obtain ⟨hx,hm⟩ := mem_inter.mp hx0
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl
        · exact (l.outside (hs hx)).elim
        · exact mem_singleton_self _
        exact (disjoint_left.mp dis (hs hx) r.inside).elim
      exact (card_le_card sn).trans (card_singleton _).le
    by_cases h' : t ∈ e
    · have hs := r.stop e (sub he) h'
      have sn : e ∩ {w,z,t} ⊆ {t} := by
        intro x hx0
        obtain ⟨hx,hm⟩ := mem_inter.mp hx0
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl
        · exact (r.outside (hs hx)).elim
        · exact (h hx).elim
        exact mem_singleton_self _
      exact (card_le_card sn).trans (card_singleton _).le
    have sn : e ∩ {w,z,t} ⊆ {w} := by
      intro x hx0
      obtain ⟨hx,hm⟩ := mem_inter.mp hx0
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact mem_singleton_self _
      · exact (h hx).elim
      exact (h' hx).elim
    exact (card_le_card sn).trans (card_singleton _).le
  refine mix_class_weak (cls.sub sub) ct lin (z := z) (t := t) (by simp) (by simp) nz ?_
  intro e he ze d hd td
  have eC := l.stop e (sub he) ze
  have dD := r.stop d (sub hd) td
  obtain ⟨i,v,defc⟩ := l.contact
  refine ⟨dis.mono eC dD,?_⟩
  have force : ∀ j ∈ G, ¬ Disjoint e j → ¬ Disjoint d j →
      ¬ Disjoint j ({w,z,t} : Finset α) → j = i := by
    intro j hj aj bj tj
    obtain ⟨p,hp,ph⟩ := not_disjoint_iff.mp aj
    obtain ⟨q,hq,qh⟩ := not_disjoint_iff.mp bj
    obtain ⟨s,sh,hs⟩ := not_disjoint_iff.mp tj
    have jw : w ∈ j := by
      simp only [mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl
      · exact sh
      · exact (disjoint_left.mp dis (l.stop _ (sub hj) sh qh) (dD hq)).elim
      exact (disjoint_left.mp dis (eC hp) (r.stop _ (sub hj) sh ph)).elim
    have no : j ∉ c.1 := by
      intro jb
      have wq := defc.valid.one_outside (fun _ he => (cls.1.1.card3 _ he).le)
        jb jw l.outside qh (disjoint_right.mp dis (dD hq))
      exact r.outside (wq.symm ▸ dD hq)
    exact (defc.unique (mem_sdiff.mpr ⟨sub hj,no⟩) ph (eC hp)).1
  exact fun j hj a b c k hk d e f => (force j hj a b c).trans (force k hk d e f).symm

end JSP621.Score
