module
public import JSP621.Defect

/-!
Two defective blocks under the weak induction. Exterior availability for
a single block supplies every demand of either block in the double
exterior whenever the prescriptions fail. This also treats base-edge
contacts, even in both directions, without a separate saving argument.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O : System α} {a b : Occ α}
  {f j T : Finset α} {u v x y z : α}

theorem Defect.complete (d : Defect O H a f u) :
    ∃ U ⊆ a.2, U.card ≤ 3 ∧ u ∈ U ∧ IsTransversal a.1 U := by
  obtain ⟨_,_,k,g,_,he,hi⟩ := d.valid
  have hu := d.inside
  rw [hi] at hu
  rw [hi,he]
  exact prescribe k g hu

theorem Defect.extend (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (hT : IsTauSet (del H a.2) T) :
    ∃ S, IsTauSet H S ∧ T ⊆ S ∧ S ⊆ T ∪ a.2 := by
  obtain ⟨U,hu,hU,huU,htr⟩ := d.complete
  have h := d.cover (isTransversal_mono subset_union_right htr)
    (isTransversal_mono subset_union_left hT.1) ⟨u,mem_inter.mpr ⟨d.hit,mem_union_right T huU⟩⟩
  refine ⟨T ∪ U,⟨h,le_antisymm ?_ (tau_le_card h)⟩,subset_union_left,
    union_subset_union (Subset.refl _) hu⟩
  have := hT.2
  have := card_union_le T U
  have := d.drop crit hne
  omega

theorem Defect.double_cover (d : Defect O H a f u) (d' : Defect O H b j v)
    (ha : IsTransversal a.1 T) (hb : IsTransversal b.1 T)
    (hf : (f ∩ T).Nonempty) (hj : (j ∩ T).Nonempty)
    (hR : IsTransversal (del H (a.2 ∪ b.2)) T) :
    IsTransversal H T := by
  refine d.cover ha ?_ hf
  intro e he
  obtain ⟨he,hdis⟩ := mem_filter.mp he
  by_cases h : e ∈ b.1
  · exact hb _ h
  by_cases hd : Disjoint e b.2
  · exact hR _ (mem_filter.mpr ⟨he,disjoint_union_right.mpr ⟨hdis,hd⟩⟩)
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hd
  rw [(d'.unique (mem_sdiff.mpr ⟨he,h⟩) hp hp').1]
  exact hj

theorem Defect.double_upper (d : Defect O H a f u) (d' : Defect O H b j v)
    (hne : ∀ e ∈ H, e.Nonempty) :
    tau H ≤ tau (del H (a.2 ∪ b.2)) + 6 := by
  obtain ⟨U,_,hU,huU,hu⟩ := d.complete
  obtain ⟨V,_,hV,hvV,hv⟩ := d'.complete
  obtain ⟨T,hT,_⟩ := exists_tauSet (E := del H (a.2 ∪ b.2))
    (fun e hm => hne _ ((del_subset _ _) hm))
  have h := d.double_cover d' (T := (T ∪ U) ∪ V)
    (isTransversal_mono (subset_union_right.trans subset_union_left) hu)
    (isTransversal_mono subset_union_right hv)
    ⟨u,mem_inter.mpr ⟨d.hit,mem_union_left _ (mem_union_right _ huU)⟩⟩
    ⟨v,mem_inter.mpr ⟨d'.hit,mem_union_right _ hvV⟩⟩
    (isTransversal_mono (subset_union_left.trans subset_union_left) hT.1)
  have := tau_le_card h
  have := hT.2
  have := card_union_le T U
  have := card_union_le (T ∪ U) V
  omega

/-- A demand of the second block on its own end can only be internal
to the first at its unique extra contact. -/
theorem Defect.end_external (d : Defect O H a f u) (d' : Defect O H b j v)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (dis : Disjoint a.2 b.2)
    (forbid : ∀ p ∈ insert u (verts a.1 \ a.2), ¬ Demand b j v y p)
    (hz : z ∈ verts b.1 \ b.2) (hz' : Enables b v y z) :
    z ∉ a.2 := by
  intro h
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp (mem_sdiff.mp hz).1
  have hf : e ∈ H \ a.1 := mem_sdiff.mpr ⟨d'.valid.2.1 he,
    disjoint_right.mp (d.valid.disjoint_base d'.valid dis h3) he⟩
  have heq := (d.unique hf hze h).2
  exact forbid z (mem_insert.mpr (Or.inl heq)) ⟨(mem_sdiff.mp hz).2,Or.inr hz'⟩

/-- Failure fixes two hard prescriptions and an external enabling end
for each. No minimum supplies both demands. -/
structure Blocked (O H : System α) (a b : Occ α) (f j : Finset α) (u v x y : α) : Prop where
  first : Defect O H a f u
  second : Defect O H b j v
  dis : Disjoint a.2 b.2
  atA : x ∈ a.2
  atB : y ∈ b.2
  hardA : ¬ Easy a u x
  hardB : ¬ Easy b v y
  bad : ¬ CanPrescribe H {x,y}

theorem Blocked.flip (s : Blocked O H a b f j u v x y) :
    Blocked O H b a j f v u y x :=
  ⟨s.second,s.first,s.dis.symm,s.atB,s.atA,s.hardB,s.hardA,by rw [pair_comm]; exact s.bad⟩

theorem Blocked.endB (s : Blocked O H a b f j u v x y)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (h3 : ∀ e ∈ H, e.card ≤ 3) :
    ∃ q ∈ verts b.1 \ b.2, q ∉ a.2 ∧ Demand b j v y q := by
  obtain ⟨q,hq,U,hU,hy,hv,htr⟩ := s.second.valid.pair s.atB s.second.inside
  have hen : Enables b v y q := ⟨U,hU,hy,hv,htr⟩
  refine ⟨q,hq,s.first.end_external s.second h3 s.dis ?_ hq hen,
    (mem_sdiff.mp hq).2,Or.inr hen⟩
  exact fun p hp h => s.bad (s.first.contact_demand s.second crit hne s.dis
    s.atA s.atB s.hardB hp h)

/-- In a failure, any minimum through a demand of A has to spend at
least three points on B. A two-point choice would supply both ends. -/
theorem Blocked.three (s : Blocked O H a b f j u v x y)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hz : z ∈ T) (hd : Demand a f u x z) (hT : IsTauSet H T) :
    3 ≤ (T ∩ b.2).card := by
  by_contra! h
  obtain ⟨q,hq,hqa,hqd⟩ := s.endB crit hne h3
  obtain ⟨he,_,_⟩ := s.second.short crit hne
    (fun e hm => hT.1 e (s.second.valid.2.1 hm)) (by omega : (T ∩ b.2).card ≤ 2)
  exact s.bad (s.first.both s.second crit hne s.dis s.atA s.atB s.hardA s.hardB
    hT hz (mem_sdiff.mp (he hq)).1 hqa hd hqd)

/-- Every external demand is individually available in the double
exterior, and removing the two blocks costs exactly six. -/
theorem Blocked.available (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) (hz : z ∈ verts H) (hn : z ∉ b.2)
    (hd : Demand a f u x z) :
    tau H = tau (del H (a.2 ∪ b.2)) + 6 ∧ Available (del H (a.2 ∪ b.2)) z := by
  have hav : Available (del H a.2) z := by
    obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := s.first.valid
    have h := s.first.one
    rw [hE,hI] at h
    rw [hE] at ho hb
    change 2 - (contacts H k g).card = 1 at h
    rw [hI]
    exact scored_exterior_available w hw hc hne crit h3 ih hpos hg ho hb (by omega) z
      (mem_sdiff.mpr ⟨hz,hI ▸ hd.1⟩)
  obtain ⟨T,hT,hzT⟩ := hav
  obtain ⟨S,hS,hs,hsub⟩ := s.first.extend crit hne hT
  have h3b := s.three crit hne h3 (hs hzT) hd hS
  have hsub' : S ∩ b.2 ⊆ T ∩ b.2 := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨(mem_union.mp (hsub hp)).resolve_right (disjoint_right.mp s.dis hb),hb⟩
  have hcard := card_le_card hsub'
  have hR : IsTransversal (del H (a.2 ∪ b.2)) (T \ b.2) := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := disjoint_union_right.mp hd
    obtain ⟨p,hp⟩ := hT.1 _ (mem_filter.mpr ⟨he,ha⟩)
    obtain ⟨hpe,hpt⟩ := mem_inter.mp hp
    exact ⟨p,mem_inter.mpr ⟨hpe,mem_sdiff.mpr ⟨hpt,disjoint_left.mp hb hpe⟩⟩⟩
  have := tau_le_card hR
  have := s.first.drop crit hne
  have := s.first.double_upper s.second hne
  have := hT.2
  have := card_sdiff_add_card_inter T b.2
  exact ⟨by omega,T \ b.2,⟨hR,by omega⟩,mem_sdiff.mpr ⟨hzT,hn⟩⟩

theorem Defect.fill_demand (d : Defect O H a f u) (hx : x ∈ a.2) (hz : z ∈ T)
    (hd : Demand a f u x z) :
    ∃ U : Finset α, U.card ≤ 3 ∧ x ∈ U ∧ IsTransversal a.1 (T ∪ U) ∧
      (f ∩ (T ∪ U)).Nonempty := by
  rcases hd.2 with h|⟨U,hU,hxU,huU,ht⟩
  · obtain ⟨U,hU,hxU,ht⟩ := d.valid.single hx
    exact ⟨U,hU,hxU,isTransversal_mono subset_union_right ht,
      z,mem_inter.mpr ⟨h,mem_union_left _ hz⟩⟩
  exact ⟨U,hU,hxU,isTransversal_mono (insert_subset (mem_union_left _ hz) subset_union_right) ht,
    u,mem_inter.mpr ⟨d.hit,mem_union_right _ huU⟩⟩

theorem Blocked.excludes (s : Blocked O H a b f j u v x y)
    (ht : tau H = tau (del H (a.2 ∪ b.2)) + 6)
    (hT : IsTauSet (del H (a.2 ∪ b.2)) T)
    (hz : z ∈ T) (hd : Demand a f u x z) :
    j ∉ a.1 ∧ ∀ p ∈ T, ¬ Demand b j v y p := by
  obtain ⟨U,hU,hxU,hu,hf⟩ := s.first.fill_demand s.atA hz hd
  have hfinish : ∀ V : Finset α, V.card ≤ 3 → y ∈ V → IsTransversal b.1 (T ∪ V) →
      (j ∩ ((T ∪ U) ∪ V)).Nonempty → False := by
    intro V hV hyV hv hj
    have h := s.first.double_cover s.second (T := (T ∪ U) ∪ V)
      (isTransversal_mono subset_union_left hu)
      (isTransversal_mono (union_subset_union subset_union_left (Subset.refl _)) hv)
      (hf.mono (inter_subset_inter (Subset.refl _) subset_union_left)) hj
      (isTransversal_mono (subset_union_left.trans subset_union_left) hT.1)
    apply s.bad
    refine ⟨_,⟨h,le_antisymm ?_ (tau_le_card h)⟩,by simp [insert_subset_iff,hxU,hyV]⟩
    have := card_union_le T U
    have := card_union_le (T ∪ U) V
    have := hT.2
    omega
  constructor
  · intro hj
    obtain ⟨V,hV,hyV,hv⟩ := s.second.valid.single s.atB
    exact hfinish V hV hyV (isTransversal_mono subset_union_right hv)
      (isTransversal_mono subset_union_left hu j hj)
  intro p hp hpd
  obtain ⟨V,hV,hyV,hv,hj⟩ := s.second.fill_demand s.atB hp hpd
  exact hfinish V hV hyV hv (hj.mono (inter_subset_inter (Subset.refl _)
    (union_subset_union subset_union_left (Subset.refl _))))

/-- The second extra edge cannot be a base edge of the first block.
Applying this also to the flipped pair excludes mutual end contacts. -/
theorem Blocked.separate (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) :
    tau H = tau (del H (a.2 ∪ b.2)) + 6 ∧ j ∉ a.1 ∧ Disjoint j a.2 := by
  obtain ⟨z,hz,hn,hd⟩ := s.flip.endB crit hne h3
  have hzH := verts_mono s.first.valid.2.1 (mem_sdiff.mp hz).1
  obtain ⟨ht,T,hT,hzT⟩ := s.available w hw hc hne crit h3 ih hpos hzH hn hd
  have hj := (s.excludes ht hT hzT hd).1
  refine ⟨ht,hj,disjoint_left.mpr ?_⟩
  intro p hp hm
  have h := (s.first.unique (mem_sdiff.mpr ⟨(mem_sdiff.mp s.second.extra).1,hj⟩) hp hm).1
  subst j
  exact s.bad (s.first.shared s.second crit hne s.dis s.atA s.atB s.hardB)

/-- The whole off-edge lies in the double exterior and every one of
its points occurs in a minimum there. -/
theorem Blocked.arm (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) (hz : z ∈ f.erase u) :
    Available (del H (a.2 ∪ b.2)) z ∧ z ∉ verts b.1 := by
  obtain ⟨hne',hz⟩ := mem_erase.mp hz
  have ha : z ∉ a.2 := fun hm => hne' (s.first.unique s.first.extra hz hm).2
  have hd : Demand a f u x z := ⟨ha,Or.inl hz⟩
  have hb := disjoint_left.mp (s.flip.separate w hw hc hne crit h3 ih hpos).2.2 hz
  have hzH := mem_verts_of_mem (mem_sdiff.mp s.first.extra).1 hz
  refine ⟨(s.available w hw hc hne crit h3 ih hpos hzH hb hd).2,?_⟩
  intro h
  apply s.flip.bad
  exact s.second.contact_demand s.first crit hne s.dis.symm s.atB s.atA s.hardA
    (mem_insert_of_mem (mem_sdiff.mpr ⟨h,hb⟩)) hd

theorem Blocked.disjoint (s : Blocked O H a b f j u v x y)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) : Disjoint f j := by
  have ha := (s.separate w hw hc hne crit h3 ih hpos).2.2
  have hb := (s.flip.separate w hw hc hne crit h3 ih hpos).2.2
  apply disjoint_left.mpr
  intro p hp hp'
  exact s.bad (s.first.common s.second crit hne s.dis s.atA s.atB s.hardA s.hardB
    (mem_verts_of_mem (mem_sdiff.mp s.first.extra).1 hp)
    ⟨disjoint_left.mp ha hp',Or.inl hp⟩ ⟨disjoint_left.mp hb hp,Or.inl hp'⟩)

/-- Thus in the separate-edge case there are two individually
available but jointly impossible sets, even before adding any arms. -/
theorem Blocked.no_joint (s : Blocked O H a b f j u v x y)
    (ht : tau H = tau (del H (a.2 ∪ b.2)) + 6)
    (hT : IsTauSet (del H (a.2 ∪ b.2)) T)
    (hm : (f.erase u ∩ T).Nonempty) : Disjoint (j.erase v) T := by
  obtain ⟨p,hp⟩ := hm
  obtain ⟨hp,hpT⟩ := mem_inter.mp hp
  obtain ⟨hp',hp⟩ := mem_erase.mp hp
  have hd : Demand a f u x p :=
    ⟨fun h => hp' (s.first.unique s.first.extra hp h).2,Or.inl hp⟩
  apply disjoint_left.mpr
  intro q hq hqT
  obtain ⟨hq',hq⟩ := mem_erase.mp hq
  exact (s.excludes ht hT hpT hd).2 _ hqT
    ⟨fun h => hq' (s.second.unique s.second.extra hq h).2,Or.inl hq⟩

end JSP621.Score
