module
public import JSP621.Twin

/-!
A direct method for two defective blocks. A hard prescription is universal.
One can make such a prescription in any minimum which meets the extra
edge externally or contains an enabling end, while keeping its entire
exterior fixed.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O : System α} {a b : Occ α}
  {f j T : Finset α} {u v x y z : α}

/-- The unique extra incidence of a defective block. -/
structure Defect (O H : System α) (a : Occ α) (f : Finset α) (u : α) : Prop where
  valid : Valid O H a
  one : score H a.1 a.2 = 1
  extra : f ∈ H \ a.1
  hit : u ∈ f
  inside : u ∈ a.2

theorem Valid.defect (ha : Valid O H a) (hs : score H a.1 a.2 = 1) :
    ∃ f u, Defect O H a f u := by
  have h : 0 < (positions (H \ a.1) a.2).card := by unfold score at hs; omega
  obtain ⟨⟨f,u⟩,hp⟩ := card_pos.mp h
  obtain ⟨hf,hu⟩ := mem_sigma.mp hp
  exact ⟨f,u,ha,hs,hf,(mem_inter.mp hu).1,(mem_inter.mp hu).2⟩

def Easy (a : Occ α) (u x : α) : Prop :=
  ∃ U : Finset α, U.card ≤ 3 ∧ x ∈ U ∧ u ∈ U ∧ IsTransversal a.1 U

def Enables (a : Occ α) (u x z : α) : Prop :=
  ∃ U : Finset α, U.card ≤ 3 ∧ x ∈ U ∧ u ∈ U ∧ IsTransversal a.1 (insert z U)

def Demand (a : Occ α) (f : Finset α) (u x z : α) : Prop :=
  z ∉ a.2 ∧ (z ∈ f ∨ Enables a u x z)

theorem Defect.unique (d : Defect O H a f u) (hj : j ∈ H \ a.1)
    (hv : v ∈ j) (hm : v ∈ a.2) : j = f ∧ v = u := by
  have h1 : (⟨j,v⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
    mem_sigma.mpr ⟨hj,mem_inter.mpr ⟨hv,hm⟩⟩
  have h2 : (⟨f,u⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
    mem_sigma.mpr ⟨d.extra,mem_inter.mpr ⟨d.hit,d.inside⟩⟩
  have := d.one
  unfold score at this
  have h := card_le_one.mp (by omega : (positions (H \ a.1) a.2).card ≤ 1) _ h1 _ h2
  cases h
  exact ⟨rfl,rfl⟩

theorem Defect.cover (d : Defect O H a f u)
    (hb : IsTransversal a.1 T) (hR : IsTransversal (del H a.2) T)
    (hf : (f ∩ T).Nonempty) : IsTransversal H T := by
  intro e he
  by_cases h : e ∈ a.1
  · exact hb _ h
  by_cases hd : Disjoint e a.2
  · exact hR _ (mem_filter.mpr ⟨he,hd⟩)
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hd
  rw [(d.unique (mem_sdiff.mpr ⟨he,h⟩) hp hp').1]
  exact hf

theorem Defect.drop (d : Defect O H a f u) (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) :
    tau H = tau (del H a.2) + 3 := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have h := d.one
  rw [hE,hI] at h
  rw [hE] at hb
  rw [hI]
  change 2 - (contacts H k g).card = 1 at h
  exact Block.drop crit hne hg hb (by omega)

theorem Defect.easy_pair (d : Defect O H a f u) (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) (hx : Easy a u x) (hy : y ∈ verts H \ a.2) :
    CanPrescribe H {x,y} := by
  have hav : Available (del H a.2) y := by
    obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := d.valid
    have h := d.one
    rw [hE,hI] at h
    rw [hE] at ho hb
    rw [hI] at hy ⊢
    change 2 - (contacts H k g).card = 1 at h
    exact scored_exterior_available w hw hc hne crit h3 ih hpos hg ho hb (by omega) y hy
  obtain ⟨T,hT,hyT⟩ := hav
  obtain ⟨U,hU,hxU,hu,htr⟩ := hx
  have h := d.cover (isTransversal_mono subset_union_left htr)
    (isTransversal_mono subset_union_right hT.1) ⟨u,mem_inter.mpr ⟨d.hit,mem_union_left T hu⟩⟩
  refine ⟨U ∪ T,⟨h,le_antisymm ?_ (tau_le_card h)⟩,by simp [insert_subset_iff,hxU,hyT]⟩
  have := hT.2
  have := card_union_le U T
  have := d.drop crit hne
  omega

theorem Valid.ends (_ha : Valid O H a) {k : Fin 3} {g : ℕ → α}
    (hE : a.1 = edges k g) (hI : a.2 = inside g) (hg : Set.InjOn g ↑(ends ∪ interior)) :
    verts a.1 \ a.2 = ends.image g := by
  rw [hE,hI]
  refine Subset.antisymm ?_ (end_support (Subset.refl _) hg)
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hv
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxe
  exact mem_image_of_mem _ ((mem_union.mp (label_mem hf hi)).resolve_right
    (fun h => hn (mem_image_of_mem _ h)))

theorem Defect.hard_universal (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (hx : x ∈ a.2) (hard : ¬ Easy a u x) :
    ∃ U : Finset α, U.card ≤ 2 ∧ x ∈ U ∧ IsTransversal a.1 ((verts a.1 \ a.2) ∪ U) := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have hu := d.inside
  have hf := d.extra
  have hhit := d.hit
  have h := d.one
  rw [hE] at hb hf
  rw [hE,hI] at h
  rw [hI] at hu hx
  change 2 - (contacts H k g).card = 1 at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
  have hni := (defective crit hne hg hb (by omega) hf hi hhit).1
  have hil : i ≠ l := by
    rintro rfl
    obtain ⟨U,hU,hxU,hh⟩ := d.valid.single d.inside
    exact hard ⟨U,hU,hxU,hxU,hh⟩
  have hbad : ¬ possible k ∅ {i,l} := by
    rintro ⟨S,hS,hsub⟩
    obtain ⟨_,hc,hh⟩ := mem_optima.mp hS
    have h3 : S.card = 3 := hc.trans (by decide)
    apply hard
    refine ⟨S.image g,card_image_le.trans h3.le,mem_image_of_mem _ (hsub (by simp)),
      mem_image_of_mem _ (hsub (by simp)),?_⟩
    rw [hE]
    exact hits_image hh g (by simp) (Subset.refl _)
  have hpair : ({i,l} : Finset ℕ) ∈ interior.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hl),card_pair hil⟩
  obtain ⟨j,hj⟩ := (incompatible k _ hpair hbad).1
  obtain ⟨hj,hju⟩ := mem_inter.mp hj
  have hjl : j = l := mem_singleton.mp ((mem_insert.mp hj).resolve_left (fun h => hni (h ▸ hju)))
  subst j
  have hp := prescriptions k ends (mem_powerset.mpr (Subset.refl _))
  rw [ite_eq_left rfl] at hp
  obtain ⟨U,hU,hlU⟩ := mem_biUnion.mp (hp.symm ▸ hju : l ∈ (optima k ends).biUnion id)
  obtain ⟨_,hc,hh⟩ := mem_optima.mp hU
  have h2 : U.card = 2 := hc.trans (by decide)
  refine ⟨U.image g,card_image_le.trans h2.le,mem_image_of_mem _ hlU,?_⟩
  rw [d.valid.ends hE hI hg,hE]
  exact hits_image hh g subset_union_left subset_union_right

theorem Defect.saved (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) :
    ∃ R, IsTauSet (del H a.2) R ∧ (verts a.1 \ a.2) ⊆ R := by
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := d.valid
  have hu := d.inside
  have hf := d.extra
  have h := d.one
  rw [d.valid.ends hE hI hg,hI]
  rw [hE] at hb hf
  rw [hE,hI] at h
  rw [hI] at hu
  change 2 - (contacts H k g).card = 1 at h
  obtain ⟨T,hT,_⟩ := exists_tauSet (E := H.erase f)
    (fun e he => hne e (mem_of_mem_erase he))
  obtain ⟨hR,_,hE',_⟩ := saving crit hne hg hb (by omega) hf
    (not_disjoint_iff.mpr ⟨u,d.hit,hu⟩) hT
  exact ⟨_,hR,hE'⟩

/-- A two-point choice in the interior necessarily misses the contact. -/
theorem Defect.short (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (ht : IsTransversal a.1 T)
    (hs : (T ∩ a.2).card ≤ 2) :
    (verts a.1 \ a.2) ⊆ T \ a.2 ∧ 2 ≤ (T ∩ a.2).card ∧ Disjoint f (T ∩ a.2) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,_,k,g,hg,hE,hI⟩ := d.valid
    have hE' := d.valid.ends hE hI hg
    rw [hE] at ht
    rw [hI] at hs
    intro p hp
    exact mem_sdiff.mpr ⟨two_forces_ends (hg.mono (coe_subset.mpr subset_union_right))
      ht hs (hE' ▸ hp),(mem_sdiff.mp hp).2⟩
  · obtain ⟨_,_,k,g,hg,hE,hI⟩ := d.valid
    rw [hE] at ht
    rw [hI]
    exact internal_two (k := k) (hg.mono (coe_subset.mpr subset_union_right)) (fun e he _ => ht e he)
  obtain ⟨R,hR,he⟩ := d.saved crit hne
  by_contra h
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
  have hbase : IsTransversal a.1 (R ∪ (T ∩ a.2)) := by
    intro e hem
    obtain ⟨p,hp⟩ := ht e hem
    obtain ⟨hp,hpT⟩ := mem_inter.mp hp
    refine ⟨p,mem_inter.mpr ⟨hp,?_⟩⟩
    by_cases h : p ∈ a.2
    · exact mem_union_right _ (mem_inter.mpr ⟨hpT,h⟩)
    exact mem_union_left _ (he (mem_sdiff.mpr ⟨mem_verts_of_mem hem hp,h⟩))
  have := tau_le_card (d.cover hbase (isTransversal_mono subset_union_left hR.1)
    ⟨z,mem_inter.mpr ⟨hz,mem_union_right _ hz'⟩⟩)
  have := card_union_le R (T ∩ a.2)
  have := hR.2
  have := d.drop crit hne
  omega

theorem Defect.adjust (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (hx : x ∈ a.2) (hard : ¬ Easy a u x)
    (hT : IsTauSet H T) (hz : z ∈ T) (hd : Demand a f u x z) :
    ∃ S, IsTauSet H S ∧ x ∈ S ∧ T \ a.2 ⊆ S := by
  let R := T \ a.2
  have hr : IsTransversal (del H a.2) R := by
    intro e he
    obtain ⟨he,hdis⟩ := mem_filter.mp he
    obtain ⟨p,hp⟩ := hT.1 e he
    obtain ⟨hp,hpT⟩ := mem_inter.mp hp
    exact ⟨p,mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨hpT,disjoint_left.mp hdis hp⟩⟩⟩
  have hfinish : ∀ U : Finset α, U.card ≤ (T ∩ a.2).card → x ∈ U →
      IsTransversal a.1 (R ∪ U) → (f ∩ (R ∪ U)).Nonempty →
      ∃ S, IsTauSet H S ∧ x ∈ S ∧ T \ a.2 ⊆ S := by
    intro U hU hxU htr hf
    have h := d.cover htr (isTransversal_mono subset_union_left hr) hf
    refine ⟨R ∪ U,⟨h,le_antisymm ?_ (tau_le_card h)⟩,mem_union_right _ hxU,subset_union_left⟩
    have := card_union_le R U
    have hs : R.card + (T ∩ a.2).card = T.card := card_sdiff_add_card_inter _ _
    have := hT.2
    omega
  by_cases hs : (T ∩ a.2).card ≤ 2
  · obtain ⟨he,h2,hdis⟩ := d.short crit hne (fun e hem => hT.1 e (d.valid.2.1 hem)) hs
    obtain ⟨U,hU,hxU,htr⟩ := d.hard_universal crit hne hx hard
    refine hfinish U (hU.trans h2) hxU (isTransversal_mono (union_subset_union he
      (Subset.refl _)) htr) ?_
    obtain ⟨p,hp⟩ := hT.1 f (mem_sdiff.mp d.extra).1
    obtain ⟨hp,hpT⟩ := mem_inter.mp hp
    exact ⟨p,mem_inter.mpr ⟨hp,mem_union_left _ (mem_sdiff.mpr
      ⟨hpT,fun h => disjoint_left.mp hdis hp (mem_inter.mpr ⟨hpT,h⟩)⟩)⟩⟩
  have hzR : z ∈ R := mem_sdiff.mpr ⟨hz,hd.1⟩
  rcases hd.2 with hf|⟨U,hU,hxU,huU,htr⟩
  · obtain ⟨U,hU,hxU,htr⟩ := d.valid.single hx
    exact hfinish U (by omega) hxU (isTransversal_mono subset_union_right htr)
      ⟨z,mem_inter.mpr ⟨hf,mem_union_left _ hzR⟩⟩
  exact hfinish U (by omega) hxU (isTransversal_mono
    (insert_subset (mem_union_left _ hzR) subset_union_right) htr)
    ⟨u,mem_inter.mpr ⟨d.hit,mem_union_right _ huU⟩⟩

/-- A single minimum supplying both demands gives the prescribed pair.
The first demand may be internal to the second block, provided the second
is external to the first. -/
theorem Defect.both (d : Defect O H a f u) (d' : Defect O H b j v)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (dis : Disjoint a.2 b.2)
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hard : ¬ Easy a u x) (hard' : ¬ Easy b v y)
    {p q : α} (hT : IsTauSet H T) (hp : p ∈ T) (hq : q ∈ T) (hn : q ∉ a.2)
    (hA : Demand a f u x p) (hB : Demand b j v y q) :
    CanPrescribe H {x,y} := by
  obtain ⟨S,hS,hxS,hs⟩ := d.adjust crit hne hx hard hT hp hA
  obtain ⟨U,hU,hyU,hu⟩ := d'.adjust crit hne hy hard' hS (hs (mem_sdiff.mpr ⟨hq,hn⟩)) hB
  exact ⟨U,hU,insert_subset (hu (mem_sdiff.mpr ⟨hxS,disjoint_left.mp dis hx⟩))
    (singleton_subset_iff.mpr hyU)⟩

theorem Defect.common (d : Defect O H a f u) (d' : Defect O H b j v)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (dis : Disjoint a.2 b.2)
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hard : ¬ Easy a u x) (hard' : ¬ Easy b v y)
    (hz : z ∈ verts H) (hA : Demand a f u x z) (hB : Demand b j v y z) :
    CanPrescribe H {x,y} := by
  obtain ⟨T,hT,hzT⟩ := crit.available hne hz
  exact d.both d' crit hne dis hx hy hard hard' hT hzT hzT hA.1 hA hB

/-- A saving on the extra edge supplies both ends of the block.
It can be completed with the contact and any prescribed interior point. -/
theorem Defect.through_contact (d : Defect O H a f u) (crit : Critical H)
    (hne : ∀ e ∈ H, e.Nonempty) (hx : x ∈ a.2) :
    ∃ T, IsTauSet H T ∧ x ∈ T ∧ insert u (verts a.1 \ a.2) ⊆ T := by
  obtain ⟨R,hR,he⟩ := d.saved crit hne
  obtain ⟨z,hz,U,hU,hxU,huU,htr⟩ := d.valid.pair hx d.inside
  have h := d.cover (isTransversal_mono
      (insert_subset (mem_union_left U (he hz)) subset_union_right) htr)
    (isTransversal_mono subset_union_left hR.1) ⟨u,mem_inter.mpr ⟨d.hit,mem_union_right R huU⟩⟩
  refine ⟨R ∪ U,⟨h,le_antisymm ?_ (tau_le_card h)⟩,mem_union_right _ hxU,
    insert_subset (mem_union_right _ huU) (he.trans subset_union_left)⟩
  have := hR.2
  have := card_union_le R U
  have := d.drop crit hne
  omega

theorem Defect.contact_demand (d : Defect O H a f u) (d' : Defect O H b j v)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (dis : Disjoint a.2 b.2)
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hard' : ¬ Easy b v y)
    (hz : z ∈ insert u (verts a.1 \ a.2)) (hB : Demand b j v y z) :
    CanPrescribe H {x,y} := by
  obtain ⟨T,hT,hxT,hs⟩ := d.through_contact crit hne hx
  obtain ⟨U,hU,hyU,hu⟩ := d'.adjust crit hne hy hard' hT (hs hz) hB
  exact ⟨U,hU,insert_subset (hu (mem_sdiff.mpr ⟨hxT,disjoint_left.mp dis hx⟩))
    (singleton_subset_iff.mpr hyU)⟩

/-- This includes the two-element shared edge. -/
theorem Defect.shared (d : Defect O H a f u) (d' : Defect O H b f v)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty) (dis : Disjoint a.2 b.2)
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hard' : ¬ Easy b v y) :
    CanPrescribe H {x,y} :=
  d.contact_demand d' crit hne dis hx hy hard' (mem_insert_self _ _)
    ⟨disjoint_left.mp dis d.inside,Or.inl d.hit⟩

/-- At failure the prescribed point is incompatible with *each* demand
of the other block, without any restriction on the demand's position
relative to this block. -/
theorem Defect.incompatible (d : Defect O H a f u)
    (crit : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hx : x ∈ a.2) (hy : y ∉ a.2) (hard : ¬ Easy a u x)
    (hbad : ¬ CanPrescribe H {x,y}) (hd : Demand a f u x z) :
    ¬ CanPrescribe H {z,y} := by
  rintro ⟨T,hT,ht⟩
  obtain ⟨U,hU,hxU,hs⟩ := d.adjust crit hne hx hard hT (ht (by simp)) hd
  exact hbad ⟨U,hU,insert_subset hxU (singleton_subset_iff.mpr
    (hs (mem_sdiff.mpr ⟨ht (by simp),hy⟩)))⟩

/-- Exact direct reduction. A failure requires two hard prescriptions,
two different extra edges, and the incompatibility of every pair of
demands exterior to the two blocks. -/
theorem Defect.failure (d : Defect O H a f u) (d' : Defect O H b j v)
    (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hpos : Nonnegative w O H) (dis : Disjoint a.2 b.2)
    (hx : x ∈ a.2) (hy : y ∈ b.2) (hbad : ¬ CanPrescribe H {x,y}) :
    ¬ Easy a u x ∧ ¬ Easy b v y ∧ f ≠ j ∧
    (∀ z ∈ insert u (verts a.1 \ a.2), ¬ Demand b j v y z) ∧
    (∀ p q, Demand a f u x p → Demand b j v y q → q ∉ a.2 →
      ¬ CanPrescribe H {p,q}) := by
  have hA : ¬ Easy a u x := fun h => hbad (d.easy_pair w hw hc hne crit h3 ih hpos h
    (mem_sdiff.mpr ⟨d'.valid.support hy,disjoint_right.mp dis hy⟩))
  have hB : ¬ Easy b v y := by
    intro h
    apply hbad
    rw [pair_comm]
    exact d'.easy_pair w hw hc hne crit h3 ih hpos h
      (mem_sdiff.mpr ⟨d.valid.support hx,disjoint_left.mp dis hx⟩)
  refine ⟨hA,hB,?_,fun z hz h => hbad (d.contact_demand d' crit hne dis hx hy hB hz h),?_⟩
  · rintro rfl
    exact hbad (d.shared d' crit hne dis hx hy hB)
  rintro p q hp hq hn ⟨T,hT,ht⟩
  exact hbad (d.both d' crit hne dis hx hy hA hB hT (ht (by simp)) (ht (by simp)) hn hp hq)

end JSP621.Score
