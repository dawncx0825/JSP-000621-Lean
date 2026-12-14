module
public import JSP621.MarkGain

/-! Construction of the two new demands in the old vertex type.
No fresh points and no restrictions on the relative placement of ends
are required. -/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O : System α} {a b : Occ α}
  {f j : Finset α} {u v x y z : α}

theorem Defect.avoids_ends (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) :
    Disjoint f (verts a.1 \ a.2) := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have hu := d.inside
  have hf := d.extra
  have hhit := d.hit
  have h := d.one
  rw [d.valid.ends hE hI hg]
  rw [hE] at hb hf
  rw [hE,hI] at h
  rw [hI] at hu
  change 2 - (contacts H k g).card = 1 at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact (defective crit hne hg hb (by omega) hf hi hhit).2

theorem Defect.deleted (d : Defect O H a f u) :
    H \ del H a.2 = insert f a.1 := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_cases hm : e ∈ a.1
    · exact mem_insert_of_mem hm
    have h : ¬ Disjoint e a.2 := fun hd => hn (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp h
    exact mem_insert.mpr (Or.inl (d.unique (mem_sdiff.mpr ⟨he,hm⟩) hp hp').1)
  intro he
  rcases mem_insert.mp he with rfl|h
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp d.extra).1,fun h =>
      disjoint_left.mp (mem_filter.mp h).2 d.hit d.inside⟩
  refine mem_sdiff.mpr ⟨d.valid.2.1 h,fun hn => ?_⟩
  have := d.valid.two_inside h
  rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp hn).2,card_empty] at this
  omega

theorem Blocked.removed (s : Blocked O H a b f j u v x y) :
    H \ exterior H a b = a.1 ∪ b.1 ∪ ({f,j} : System α) := by
  have h : H \ exterior H a b = H \ del H a.2 ∪ (H \ del H b.2) := by
    ext e
    simp only [mem_sdiff,exterior,del,mem_filter,disjoint_union_right,mem_union]
    tauto
  rw [h,s.first.deleted,s.second.deleted]
  ext e
  simp only [mem_insert,mem_union,mem_singleton]
  tauto

theorem available_mem {G : System α} (h : Available G z) : z ∈ verts G := by
  obtain ⟨T,hT,hz⟩ := h
  by_contra hn
  have ht : IsTransversal G (T.erase z) := by
    intro e he
    obtain ⟨p,hp⟩ := hT.1 e he
    obtain ⟨hp,hpT⟩ := mem_inter.mp hp
    exact ⟨p,mem_inter.mpr ⟨hp,mem_erase.mpr
      ⟨fun heq => hn (mem_verts_of_mem he (heq ▸ hp)),hpT⟩⟩⟩
  have := tau_le_card ht
  have := card_erase_lt_of_mem hz
  have := hT.2
  omega

theorem Blocked.make_arm (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) :
    ∃ p ∈ verts a.1 \ a.2, (armEdge f u p).card = f.card ∧
      ∀ z ∈ armEdge f u p, Demand a f u x z ∧ Available (exterior H a b) z := by
  obtain ⟨p,hp,hp',hd⟩ := s.flip.endB crit hne h3
  refine ⟨p,hp,?_,?_⟩
  · have hn : p ∉ f := disjoint_right.mp (s.first.avoids_ends crit hne) hp
    unfold armEdge
    rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_add_one s.first.hit]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨hd,(s.available w hw hc hne crit h3 ih hpos
      (verts_mono s.first.valid.2.1 (mem_sdiff.mp hp).1) hp' hd).2⟩
  obtain ⟨hn,hf⟩ := mem_erase.mp hz
  exact ⟨⟨fun h => hn (s.first.unique s.first.extra hf h).2,Or.inl hf⟩,
    (s.arm w hw hc hne crit h3 ih hpos hz).1⟩

theorem Blocked.replacement (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) :
    ∃ p q, Replacement H a b f j u v p q := by
  obtain ⟨p,hp,hpa,hA⟩ := s.make_arm w hw hc hne crit h3 ih hpos
  obtain ⟨q,hq,hqb,hB⟩ := s.flip.make_arm w hw hc hne crit h3 ih hpos
  have ht := s.separate w hw hc hne crit h3 ih hpos
  have ht' := s.flip.separate w hw hc hne crit h3 ih hpos
  have hfj : f ≠ j := fun h => s.bad
    (s.first.shared (h.symm ▸ s.second) crit hne s.dis s.atA s.atB s.hardB)
  let G := exterior H a b
  let A := armEdge f u p
  let B := armEdge j v q
  have hA' : ∀ z ∈ A, Available G z := fun _ h => (hA _ h).2
  have hB' : ∀ z ∈ B, Available G z := by
    intro z hz
    have h := (hB z hz).2
    unfold exterior at h
    rw [union_comm] at h
    exact h
  have hun : ∀ T, IsTauSet G T → (A ∩ T).Nonempty → Disjoint B T := by
    rintro T hT ⟨z,hz⟩
    obtain ⟨hz,hzT⟩ := mem_inter.mp hz
    exact disjoint_left.mpr fun r hr hrT =>
      (s.excludes ht.1 hT hzT (hA _ hz).1).2 _ hrT (hB _ hr).1
  have hpA : p ∈ A := mem_insert_self _ _
  have hqB : q ∈ B := mem_insert_self _ _
  refine ⟨p,q,hp,hq,s.removed,fun _ h => available_mem (hA' _ h),
    fun _ h => available_mem (hB' _ h),hpa,hqb,?_,?_,?_,hA',hB',hun,?_,?_,hfj,?_,?_,ht.1⟩
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨T,hT,hzT⟩ := hA' z hz
    exact disjoint_left.mp (hun T hT ⟨z,mem_inter.mpr ⟨hz,hzT⟩⟩) hz' hzT
  · intro h
    obtain ⟨T,hT,hqT⟩ := hB' q hqB
    exact disjoint_left.mp (hun T hT (hT.1 _ h)) hqB hqT
  · intro h
    obtain ⟨T,hT,hpT⟩ := hA' p hpA
    have hd := hun T hT ⟨p,mem_inter.mpr ⟨hpA,hpT⟩⟩
    obtain ⟨z,hz⟩ := hT.1 _ h
    exact disjoint_left.mp hd (mem_inter.mp hz).1 (mem_inter.mp hz).2
  · rw [s.removed]
    simp
  · rw [s.removed]
    simp
  · have hv := card_verts_eq_del (union_subset s.first.valid.support s.second.valid.support)
    rw [card_union_of_disjoint s.dis,s.first.valid.seven,s.second.valid.seven] at hv
    unfold exterior
    omega
  have hd : Disjoint (a.1 ∪ b.1) ({f,j} : System α) := by
    have hf := (mem_sdiff.mp s.first.extra).2
    have hj := (mem_sdiff.mp s.second.extra).2
    apply disjoint_right.mpr
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact fun hm => (mem_union.mp hm).elim hf ht'.2.1
    have heq := mem_singleton.mp he
    subst e
    exact fun hm => (mem_union.mp hm).elim ht.2.1 hj
  have h := card_sdiff_add_card_eq_card (show exterior H a b ⊆ H from del_subset _ _)
  rw [s.removed,card_union_of_disjoint hd,card_pair hfj,
    card_union_of_disjoint (s.first.valid.disjoint_base s.second.valid s.dis h3),
    s.first.valid.six,s.second.valid.six] at h
  omega

/-- A failed assertion for any disjoint family produces an actual
replacement on the original vertex type. -/
theorem defective_replacement (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) {P : Finset (Occ α)} (hp : Family O H P)
    (hbad : ¬ DefectivePairs H P Prod.fst Prod.snd) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ f j u v x y p q,
      Blocked O H a b f j u v x y ∧ Replacement H a b f j u v p q := by
  unfold DefectivePairs at hbad
  push Not at hbad
  obtain ⟨a,ha,b,hb,hab,sa,sb,x,hx,y,hy,hn⟩ := hbad
  obtain ⟨f,u,d⟩ := (hp.1 a ha).defect sa
  obtain ⟨j,v,d'⟩ := (hp.1 b hb).defect sb
  obtain ⟨hA,hB,_⟩ := d.failure d' w hw hc hne crit h3 ih hpos (hp.2 ha hb hab) hx hy hn
  have s : Blocked O H a b f j u v x y := ⟨d,d',hp.2 ha hb hab,hx,hy,hA,hB,hn⟩
  obtain ⟨p,q,h⟩ := s.replacement w hw hc hne crit h3 ih hpos
  exact ⟨a,ha,b,hb,f,j,u,v,x,y,p,q,s,h⟩

end JSP621.Score
