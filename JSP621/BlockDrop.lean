module

public import JSP621.Critical
public import JSP621.Induction

/-!
Exact cover-number change in Liu §2.2. The lower bound uses just the
four internal edges after omitting an end edge. The upper bound applies
even when several external edges use the same interior contact.
-/

@[expose] public section

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
  {g : ℕ → α} {T f : Finset α}

set_option maxRecDepth 4096 in
theorem internal_table : ∀ b : Fin 3,
    (∃ e ∈ base b, 1 ∈ e ∧ ∃ i ∈ interior, i ∈ e) ∧
    ∀ i ∈ interior, ∃ e ∈ base b, e ⊆ interior ∧ i ∉ e := by
  decide +kernel

/-- Every interior point is avoided by an entirely internal base edge. -/
theorem internal_avoid (k : Fin 3) (hg : Set.InjOn g ↑interior) {x : α}
    (hx : x ∈ inside g) : ∃ e ∈ edges k g, e ⊆ inside g ∧ x ∉ e := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨e, he, hsub, hni⟩ := (internal_table k).2 i hi
  refine ⟨e.image g, mem_image_of_mem _ he, image_mono _ hsub, ?_⟩
  intro hm
  obtain ⟨j,hj,heq⟩ := mem_image.mp hm
  exact hni ((hg (hsub hj) hi heq) ▸ hj)

/-- Two points are needed on the internal edges alone. -/
theorem internal_two (hg : Set.InjOn g ↑interior)
    (hh : ∀ e ∈ edges k g, e ⊆ inside g → (e ∩ T).Nonempty) :
    2 ≤ (T ∩ inside g).card := by
  obtain ⟨e,he,hs,-⟩ := internal_avoid k hg
    (mem_image_of_mem _ (by decide : 3 ∈ interior))
  obtain ⟨x,hx⟩ := hh e he hs
  obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
  obtain ⟨f,hf,hs',hn⟩ := internal_avoid k hg (hs hxe)
  obtain ⟨y,hy⟩ := hh f hf hs'
  obtain ⟨hyf,hyt⟩ := mem_inter.mp hy
  by_contra! h
  have heq : x = y := card_le_one.mp (by omega : (T ∩ inside g).card ≤ 1)
    x (mem_inter.mpr ⟨hxt,hs hxe⟩) y (mem_inter.mpr ⟨hyt,hs' hyf⟩)
  exact hn (heq.symm ▸ hyf)

theorem end_edge (k : Fin 3) (hg : Set.InjOn g ↑(ends ∪ interior)) :
    ∃ f ∈ edges k g, ¬ Disjoint f (inside g) ∧ ¬ f ⊆ inside g := by
  obtain ⟨e,he,h1,i,hi,hie⟩ := (internal_table k).1
  refine ⟨e.image g, mem_image_of_mem _ he,
    not_disjoint_iff.mpr ⟨g i, mem_image_of_mem _ hie, mem_image_of_mem _ hi⟩, ?_⟩
  intro hsub
  obtain ⟨j,hj,heq⟩ := mem_image.mp (hsub (mem_image_of_mem _ h1))
  have : j = 1 := hg (mem_union_right _ hj) (by decide) heq
  exact (by decide : 1 ∉ interior) (this ▸ hj)

/-- Omitting any edge touching the interior leaves the exterior system
unchanged. The outside part of a saving must cover it. -/
theorem residual_transversal (hf : ¬ Disjoint f (inside g))
    (ht : IsTransversal (H.erase f) T) :
    IsTransversal (del H (inside g)) (T \ inside g) := by
  intro e he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  have hne : e ≠ f := by rintro rfl; exact hf hd
  obtain ⟨x,hx⟩ := ht e (mem_erase.mpr ⟨hne,he⟩)
  obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
  exact ⟨x, mem_inter.mpr ⟨hxe,mem_sdiff.mpr ⟨hxt, disjoint_left.mp hd hxe⟩⟩⟩

theorem drop_lower (hc : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H) :
    tau (del H (inside g)) + 3 ≤ tau H := by
  obtain ⟨f,hf,hmeet,hout⟩ := end_edge k hg
  obtain ⟨T,ht,-⟩ := exists_tauSet (E := H.erase f)
    (fun e he => hne e (mem_of_mem_erase he))
  have hs := tau_le_card (residual_transversal hmeet ht.1)
  have hi : 2 ≤ (T ∩ inside g).card := by
    apply internal_two (k := k) (hg.mono (coe_subset.mpr subset_union_right))
    intro e he hsub
    exact ht.1 e (mem_erase.mpr ⟨fun heq => hout (heq ▸ hsub),hb he⟩)
  have hsize := card_sdiff_add_card_inter T (inside g)
  have ht' := ht.2
  have hlt := hc f (hb hf)
  omega

theorem drop_upper (hne : ∀ e ∈ H, e.Nonempty) (hex : Exposed H k g) :
    tau H ≤ tau (del H (inside g)) + 3 := by
  obtain ⟨T, ht, -, hT⟩ := cover_exposed hex
  have hs : del H (inside g) ⊆ H := filter_subset _ _
  have h := union_bound (A := del H (inside g)) (B := H \ del H (inside g))
    (by rw [union_sdiff_of_subset hs]; exact hne)
  rw [union_sdiff_of_subset hs] at h
  exact h.trans (Nat.add_le_add_left ((tau_le_card hT).trans ht) _)

/-- Deleting the interior of an intact or defective block in a critical
system lowers the cover number by exactly three. -/
theorem drop (hc : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hl : (contacts H k g).card ≤ 1) :
    tau H = tau (del H (inside g)) + 3 :=
  le_antisymm (drop_upper hne (exposed_of_scored hl)) (drop_lower hc hne hg hb)

end JSP621.Block

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
  {g : ℕ → α} {T f : Finset α}

/-- The finite state 11 is forced by a cover meeting the interior in only
two points. Pull back the selected labels to the finite table. -/
theorem two_forces_ends (hg : Set.InjOn g ↑interior)
    (ht : IsTransversal (edges k g) T) (hcard : (T ∩ inside g).card ≤ 2) :
    ends.image g ⊆ T := by
  let E := ends.filter (fun i => g i ∈ T)
  let R := interior.filter (fun i => g i ∈ T)
  have he : E ⊆ ends := filter_subset _ _
  have hr : R ⊆ interior := filter_subset _ _
  have hc : R.card ≤ 2 := by
    rw [← card_image_of_injOn (hg.mono (coe_subset.mpr hr))]
    refine (card_le_card ?_).trans hcard
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2, mem_image_of_mem _ (hr hi)⟩
  have hh : hits k E R := by
    intro e hem
    obtain ⟨x, hx⟩ := ht (e.image g) (mem_image_of_mem _ hem)
    obtain ⟨hx, hxT⟩ := mem_inter.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hu : i ∈ ends ∪ interior := by
      rw [← (incidence k).2.1]
      exact mem_biUnion.mpr ⟨e, hem, hi⟩
    exact ⟨i, hi, (mem_union.mp hu).imp (fun h => mem_filter.mpr ⟨h,hxT⟩)
      (fun h => mem_filter.mpr ⟨h,hxT⟩)⟩
  have heq : E = ends := by
    by_contra h
    exact lower k E (mem_powerset.mpr he) R (mem_powerset.mpr hr)
      (by rw [cost,ite_eq_right h]; omega) hh
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (show i ∈ E by rw [heq]; exact hi)).2

/-- Every saving on the extra edge uses both ends, exactly two interior
points, and an exterior minimum. It avoids the whole omitted edge. -/
theorem saving (hc : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hl : (contacts H k g).card ≤ 1)
    (hf : f ∈ H \ edges k g) (hm : ¬ Disjoint f (inside g))
    (ht : IsTauSet (H.erase f) T) :
    IsTauSet (del H (inside g)) (T \ inside g) ∧ (T ∩ inside g).card = 2 ∧
    ends.image g ⊆ (T \ inside g) ∧ Disjoint f T := by
  obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
  have hlt := hc f hf
  have havoids : Disjoint f T := by
    by_contra ha
    have htr : IsTransversal H T := by
      intro e he
      by_cases heq : e = f
      · subst e
        obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp ha
        exact ⟨x, mem_inter.mpr ⟨hx,hx'⟩⟩
      exact ht.1 e (mem_erase.mpr ⟨heq,he⟩)
    exact hlt.not_ge ((tau_le_card htr).trans ht.2.le)
  have hgi := hg.mono (coe_subset.mpr (subset_union_right (s₁ := ends) (s₂ := interior)))
  have hhit : IsTransversal (edges k g) T := by
    intro e he
    exact ht.1 e (mem_erase.mpr ⟨fun heq => hn (heq ▸ he), hb he⟩)
  have hi := internal_two (k := k) (T := T) hgi (fun e he _ => hhit e he)
  have htr := residual_transversal hm ht.1
  have htau := tau_le_card htr
  have he := drop hc hne hg hb hl
  have hsum := card_sdiff_add_card_inter T (inside g)
  have ht' := ht.2
  refine ⟨⟨htr, by omega⟩, by omega, ?_, havoids⟩
  have hends := two_forces_ends hgi hhit (by omega)
  intro x hx
  refine mem_sdiff.mpr ⟨hends hx, ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  intro hm'
  obtain ⟨j,hj,heq⟩ := mem_image.mp hm'
  have hij : j = i := hg (mem_union_right _ hj) (mem_union_left _ hi) heq
  exact disjoint_left.mp (by decide : Disjoint ends interior) hi (hij ▸ hj)

/-- In a defective block the unique contact is not universal, and the
extra edge avoids both ends. -/
theorem defective (hc : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hl : (contacts H k g).card ≤ 1) (hf : f ∈ H \ edges k g)
    {i : ℕ} (hi : i ∈ interior) (hfi : g i ∈ f) :
    i ∉ universal k ∧ Disjoint f (ends.image g) := by
  have hi' : g i ∈ inside g := mem_image_of_mem _ hi
  have hpos : (⟨f,g i⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
    mem_sigma.mpr ⟨hf,mem_inter.mpr ⟨hfi,hi'⟩⟩
  obtain ⟨T,ht,-⟩ := exists_tauSet (E := H.erase f)
    (fun e he => hne e (mem_of_mem_erase he))
  obtain ⟨hmin,-,hends,hdis⟩ := saving hc hne hg hb hl hf
    (not_disjoint_iff.mpr ⟨g i,hfi,hi'⟩) ht
  refine ⟨?_, hdis.mono_right (hends.trans sdiff_subset)⟩
  intro hu
  have he := prescriptions k ends (mem_powerset.mpr (Subset.refl _))
  rw [ite_eq_left rfl] at he
  obtain ⟨S, hs, his⟩ := mem_biUnion.mp (he.symm ▸ hu : i ∈ (optima k ends).biUnion id)
  obtain ⟨-,hcard,hh⟩ := mem_optima.mp hs
  have htwo : S.card = 2 := hcard.trans (by decide)
  let U := (T \ inside g) ∪ S.image g
  have htr : IsTransversal H U := by
    intro e he
    by_cases hb' : e ∈ edges k g
    · exact hits_image hh g (hends.trans subset_union_left) subset_union_right e hb'
    by_cases hd : Disjoint e (inside g)
    · exact isTransversal_mono subset_union_left hmin.1 e (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨x,hxe,hx⟩ := not_disjoint_iff.mp hd
    have hpos' : (⟨e,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,hb'⟩, mem_inter.mpr ⟨hxe,hx⟩⟩
    have heq : e = f := congrArg Sigma.fst (card_le_one.mp hl _ hpos' _ hpos)
    subst e
    exact ⟨g i, mem_inter.mpr ⟨hfi,mem_union_right _ (mem_image_of_mem _ his)⟩⟩
  have htau := (tau_le_card htr).trans (card_union_le _ _)
  have hsize : (S.image g).card ≤ S.card := card_image_le
  have := hmin.2
  have := drop hc hne hg hb hl
  omega

end JSP621.Block
