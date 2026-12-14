module
public import JSP621.WeakIntact
public import JSP621.Arms

/-!
Two-contact cost for the numerical core induction. Each exterior contact
removes one available incidence. Both losses count even on the same edge.
The argument allows arbitrary weights at least two and any ordinary labels.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {k : Fin 3} {g : ℕ → α}

/-- Refine the six-edge budget by retaining all nonbase interior positions. -/
theorem block_contacts_budget (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hk : K ⊆ del H (inside g)) :
    (links H K).card + (incidences H K).card + 20 + (contacts H k g).card ≤
      4 * (H \ K).card := by
  let A := edges k g
  let J := (H \ K) \ A
  have hs : A ⊆ H \ K := gone hb hk
  have hsize : A.card = 6 := by
    unfold A edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hj : J.card + A.card = (H \ K).card := card_sdiff_add_card_eq_card hs
  have hp : (positions A (verts K)).card ≤ 2 := base_positions hg hk k
  have he : (incidences H K).card =
      (positions J (verts K)).card + (positions A (verts K)).card := by
    unfold incidences positions J
    rw [card_sigma,card_sigma,card_sigma,sum_sdiff hs]
  have hd : Disjoint (verts K) (inside g) :=
    (disjoint_verts_del H (inside g)).mono_left (verts_mono hk)
  have hdis : Disjoint (positions J (verts K)) (contacts H k g) :=
    disjoint_left.mpr fun _ hu hv => disjoint_left.mp hd
      (mem_inter.mp (mem_sigma.mp hu).2).2 (mem_inter.mp (mem_sigma.mp hv).2).2
  have hsub : positions J (verts K) ∪ contacts H k g ⊆ J.sigma id := by
    intro p hp
    rcases mem_union.mp hp with hm|hm
    · exact mem_sigma.mpr ⟨(mem_sigma.mp hm).1,(mem_inter.mp (mem_sigma.mp hm).2).1⟩
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,ha⟩ := mem_sdiff.mp he
    obtain ⟨hx,hi⟩ := mem_inter.mp hx
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he, fun h =>
      disjoint_left.mp hd (mem_verts_of_mem h hx) hi⟩,ha⟩,hx⟩
  have hpos := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_sigma] at hpos
  have hsum : ∑ e ∈ J, (id e).card ≤ ∑ _e ∈ J, 3 :=
    sum_le_sum fun e he => h3 e (mem_sdiff.mp (mem_sdiff.mp he).1).1
  simp only [sum_const,smul_eq_mul] at hsum
  have hlsub : links H K ⊆ J ∪ (positions A (verts K)).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    by_cases hm : e ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨hm,hx⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  have hl := ((card_le_card hlsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  omega

/-- Sum weak local bounds on a nonempty critical reduction and transfer
all retained scores to the parent family. -/
theorem core_restriction (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) {z : ℤ}
    (hgap : ∀ P, Family O H P → (amount H P : ℤ) + z ≤ 2 * value w H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hsub : K ⊂ H) (hkn : K.Nonempty) (hcrit : Critical K) :
    2 * value w K + z + 1 ≤
      2 * value w H + (links H K).card + (incidences H K).card := by
  have hn : ∀ e ∈ K, e.Nonempty := fun e he => hne _ (hsub.1 he)
  have hparts : ∀ C ∈ comps K, ∃ Q, Family O C Q ∧ ∃ c : ℕ, Slots H C c ∧
      2 * value w C ≤ (amount H Q : ℤ) + c + (incidences H C).card := by
    intro C hC
    have hs : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hn hC
    have hconn := component_connected hn hC
    obtain ⟨Q,hq⟩ := exists_maximizing O C
    obtain ⟨c,hslots,hle⟩ := weak_piece w hc hne crit hs (nonempty_of_mem_comps hC)
      hcc (ih C hs hcc hconn) hq (fun hnn =>
        weak_intact w (fun e he => hw e (hs.1 he)) hconn (fun e he => hne e (hs.1 he))
          hcc (fun e he => h3 e (hs.1 he)) hnn
          (fun D hd => ih D (lt_trans hd hs)) Q hq.1)
      (b := 0) (by decide) (by simp)
    exact ⟨Q,hq.1,c,hslots,by simpa using hle⟩
  choose! Q hQ using hparts
  obtain ⟨hf,he⟩ := join_families (Q := Q) hsub.1 (fun _ hC => (hQ _ hC).1)
  have hz := hgap _ hf
  rw [he,Nat.cast_sum] at hz
  have hagg := weak_aggregate w hc hne crit hsub hkn
    (fun C => amount H (Q C)) (fun _ hC => (hQ _ hC).2)
  omega

/-- Four units of excess force a drop of at least four upon deleting a
block with at least two contacts. -/
theorem core_drop_lower (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hgap : ∀ P, Family O H P → (amount H P : ℤ) + 4 ≤ 2 * value w H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : 2 ≤ (contacts H k g).card) :
    tau (del H (inside g)) + 4 ≤ tau H := by
  obtain ⟨K,hk,ht,hcrit⟩ := reduce_critical (H := del H (inside g))
    (fun e he => hne _ ((del_subset H _) he))
  have hs : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hv : (verts K).card + 7 ≤ (verts H).card := by
    have hi : (inside g).card = 7 := by
      unfold inside
      rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
      decide
    have := card_le_card (verts_mono hk)
    have := card_verts_eq_del (interior_support hb)
    omega
  by_contra! hlt
  have gain : 4 * ((H \ K).card : ℤ) - 26 ≤ 2 * value w K - 2 * value w H := by
    have h : ∑ _e ∈ H \ K, (2 : ℤ) ≤ ∑ e ∈ H \ K, (w e : ℤ) :=
      sum_le_sum fun e he => by exact_mod_cast hw e (mem_sdiff.mp he).1
    rw [sum_const,nsmul_eq_mul] at h
    have := sum_sdiff (f := fun e => (w e : ℤ)) hs.1
    unfold value
    omega
  rcases K.eq_empty_or_nonempty with hzero | hnon
  · subst K
    have hz : value w ∅ = 0 := by simp [value,tau_empty,verts]
    have hm := card_le_card hb
    unfold edges at hm
    rw [card_image_of_injOn (labels_inj hg k),(incidence k).1] at hm
    rw [sdiff_empty] at gain
    obtain ⟨P,hp⟩ := exists_maximizing O H
    have := hgap _ hp.1
    omega
  · have hbud := block_contacts_budget h3 hg hb hk
    have hagg := core_restriction w hw hc hne crit h3 hgap ih hs hnon hcrit
    omega

/-- A two-contact block has exact cost four. -/
theorem core_two_drop (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hgap : ∀ P, Family O H P → (amount H P : ℤ) + 4 ≤ 2 * value w H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    tau H = tau (del H (inside g)) + 4 := by
  obtain ⟨⟨e,x⟩,he⟩ := card_pos.mp (show 0 < (contacts H k g).card by omega)
  obtain ⟨he,hx⟩ := mem_sigma.mp he
  obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
  obtain ⟨T, ht, hT⟩ := three_after_erase (f := e) hcard
    (mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨x,hxe,hxi⟩⟩)
  obtain ⟨U,hu,-⟩ := exists_tauSet (E := del H (inside g)) (fun e he => hne _ ((del_subset H _) he))
  have h := restore_two (isTransversal_mono (subset_insert x U) hu.1) hT
    ⟨x, mem_inter.mpr ⟨hxe, mem_insert_self _ _⟩⟩
  have := card_insert_le x U
  have := hu.2
  have := core_drop_lower w hw hc hne crit h3 hgap ih hg hb hcard.ge
  omega

private theorem single_incidence {f l : Finset α} {x y : α}
    (he : contacts H k g = {⟨f,x⟩,⟨l,y⟩}) (hne : f ≠ l) :
    f ∩ inside g = {x} := by
  ext v
  constructor
  · intro hv
    have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
    have hp : (⟨f,v⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
      mem_sigma.mpr ⟨(mem_sigma.mp hf).1,hv⟩
    rw [he,mem_insert,mem_singleton] at hp
    rcases hp with ha|ha
    · exact mem_singleton.mpr (congrArg (fun p : Σ _ : Finset α, α => p.2) ha)
    exact (hne (congrArg Sigma.fst ha)).elim
  · intro hv
    rw [mem_singleton.mp hv]
    have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
    exact (mem_sigma.mp hf).2

/-- The cost-four conclusion alone forces two distinct external edges at
distinct interior points, and excludes a three-point prescription there. -/
theorem two_arms_of_drop (hn : ∀ e ∈ H, e.Nonempty)
    (hcard : (contacts H k g).card = 2)
    (hd : tau (del H (inside g)) + 4 ≤ tau H) :
    ∃ f l i j, TwoArms H k g f l i j := by
  obtain ⟨⟨f,x⟩,⟨l,y⟩,_,he⟩ := card_eq_two.mp hcard
  have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
  have hl : (⟨l,y⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
  obtain ⟨hfx,hxi⟩ := mem_inter.mp (mem_sigma.mp hf).2
  obtain ⟨hly,hyi⟩ := mem_inter.mp (mem_sigma.mp hl).2
  have hpair : externalEdges H k g = {f,l} := by
    ext e
    rw [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨hh,hd⟩ := mem_filter.mp hm
      obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
      have hp : (⟨e,v⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
        mem_sigma.mpr ⟨hh,mem_inter.mpr ⟨hv,hv'⟩⟩
      rw [he,mem_insert,mem_singleton] at hp
      exact hp.imp (congrArg Sigma.fst) (congrArg Sigma.fst)
    · rintro (rfl|rfl)
      · exact mem_filter.mpr ⟨(mem_sigma.mp hf).1,not_disjoint_iff.mpr ⟨x,hfx,hxi⟩⟩
      exact mem_filter.mpr ⟨(mem_sigma.mp hl).1,not_disjoint_iff.mpr ⟨y,hly,hyi⟩⟩
  have hne : f ≠ l ∧ x ≠ y := by
    by_contra hnxy
    have hm : ¬ Exposed H k g := by
      intro h
      have := drop_upper hn h
      omega
    apply hm
    refine ⟨x,hxi,?_⟩
    intro e he' hnb hnd
    have hee : e ∈ externalEdges H k g := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he',hnb⟩,hnd⟩
    rw [hpair,mem_insert,mem_singleton] at hee
    rcases hee with rfl|rfl
    · exact hfx
    by_cases heq : f = e
    · exact heq ▸ hfx
    have : x = y := by_contra fun hxy => hnxy ⟨heq,hxy⟩
    exact this.symm ▸ hly
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hyi
  refine ⟨f,l,i,j,hpair,hne.1,hi,hj,fun e => hne.2 (congrArg g e),
    single_incidence he hne.1,single_incidence (by rw [he,pair_comm]) hne.1.symm,?_⟩
  rintro ⟨S,hS,hs⟩
  obtain ⟨U,hU,_⟩ := exists_tauSet (E := del H (inside g)) (fun e he => hn _ ((del_subset H _) he))
  obtain ⟨_,hc,ht⟩ := mem_optima.mp hS
  have htr : IsTransversal H (U ∪ S.image g) := by
    intro e hm
    by_cases hd : Disjoint e (inside g)
    · exact isTransversal_mono subset_union_left hU.1 e (mem_filter.mpr ⟨hm,hd⟩)
    by_cases hh : e ∈ edges k g
    · exact hits_image ht g (by simp) subset_union_right e hh
    have hee : e ∈ externalEdges H k g := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hh⟩,hd⟩
    rw [hpair,mem_insert,mem_singleton] at hee
    rcases hee with rfl|rfl
    · exact ⟨g i,mem_inter.mpr ⟨hfx,mem_union_right _ (mem_image_of_mem _ (hs (by simp)))⟩⟩
    exact ⟨g j,mem_inter.mpr ⟨hly,mem_union_right _ (mem_image_of_mem _ (hs (by simp)))⟩⟩
  have hc' : S.card = 3 := hc.trans (by decide)
  have hle := (tau_le_card htr).trans (card_union_le _ _)
  have hi' : (S.image g).card ≤ S.card := card_image_le
  have := hU.2
  omega

theorem core_two_arms (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hgap : ∀ P, Family O H P → (amount H P : ℤ) + 4 ≤ 2 * value w H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    ∃ f l i j, TwoArms H k g f l i j :=
  two_arms_of_drop hne hcard (core_drop_lower w hw hc hne crit h3 hgap ih hg hb hcard.ge)

/-- A core failure with no positive score automatically has the required
four units of excess. -/
theorem gap_of_no_score {w : Finset α → ℕ} (hbad : ¬ Core w O H)
    (hz : ∀ P, Family O H P → amount H P = 0) :
    ∀ P, Family O H P → (amount H P : ℤ) + 4 ≤ 2 * value w H := by
  intro P hp
  rw [hz P hp]
  by_contra h
  apply hbad
  intro Q hq
  rw [hz Q hq.1]
  refine ⟨Or.inl (by unfold excess; omega),?_⟩
  intro _ a ha
  have hs : score H a.1 a.2 ≤ amount H Q :=
    single_le_sum (f := fun b : Occ α => score H b.1 b.2) (fun _ _ => Nat.zero_le _) ha
  rw [hz Q hq.1] at hs
  have := hq.2.1 a ha
  omega

end JSP621.Score
