module

public import JSP621.Matching

/-!
Critical systems and the corollary to Lemma 3 of Liu, §2.1.
The component argument generalizes PA757.connected_of_ncomp to nonempty
edges of arbitrary cardinality. The reduction can remove redundant edges
after any deletion without changing the transversal number.
-/

@[expose] public section

namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H K C : System α}

def Critical (H : System α) : Prop := ∀ e ∈ H, tau (H.erase e) < tau H

/-- Delete redundant edges until every edge is essential. -/
theorem reduce_critical (hne : ∀ e ∈ H, e.Nonempty) :
    ∃ K ⊆ H, tau K = tau H ∧ Critical K := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hc : Critical H
    · exact ⟨H, Subset.refl _, rfl, hc⟩
    unfold Critical at hc
    push Not at hc
    obtain ⟨e, he, hle⟩ := hc
    have hs := erase_ssubset he
    obtain ⟨K, hk, ht, hc⟩ := ih _ hs (fun g hg => hne g (hs.1 hg))
    exact ⟨K, hk.trans hs.1, ht.trans (le_antisymm (tau_mono hne hs.1) hle), hc⟩

theorem Critical.available (hc : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    {x : α} (hx : x ∈ verts H) : Available H x := by
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨T, ht, -⟩ := exists_tauSet
    (E := H.erase e) (fun g hg => hne g (mem_of_mem_erase hg))
  have hhit : IsTransversal H (insert x T) := by
    intro g hg
    by_cases h : g = e
    · subst g
      exact ⟨x, mem_inter.mpr ⟨hxe, mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) ht.1 _ (mem_erase.mpr ⟨h, hg⟩)
  refine ⟨insert x T, ⟨hhit, ?_⟩, mem_insert_self _ _⟩
  have hl := tau_le_card hhit
  have hu := card_insert_le x T
  have hs := hc e he
  have := ht.2
  omega

theorem Critical.capacity_one (hc : Critical C) (hne : ∀ e ∈ C, e.Nonempty)
    (H : System α) : HasCapacity H C 1 := by
  intro A ha hcard
  rcases A.eq_empty_or_nonempty with he | he
  · obtain ⟨T, ht, -⟩ := exists_tauSet hne
    exact ⟨T, ht, by subst A; simp [IsTransversal]⟩
  have hone := le_antisymm hcard he.card_pos
  obtain ⟨e, rfl⟩ := card_eq_one.mp hone
  obtain ⟨x, hx⟩ := (mem_filter.mp (ha (mem_singleton_self e))).2
  obtain ⟨hxe, hxv⟩ := mem_inter.mp hx
  obtain ⟨T, ht, hxt⟩ := hc.available hne hxv
  refine ⟨T, ht, ?_⟩
  intro f hf
  rw [mem_singleton.mp hf]
  exact ⟨x, mem_inter.mpr ⟨hxe, hxt⟩⟩

theorem component_connected (hne : ∀ e ∈ H, e.Nonempty) (hc : C ∈ comps H) :
    Connected C := by
  refine ⟨nonempty_of_mem_comps hc, ?_⟩
  intro A B hA hB _ hu
  subst C
  have hsub := (isClosedIn_of_mem_comps hc).1
  have h1 := ncomp_of_mem_comps hc
  by_contra! h
  have hd := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (verts A ∩ verts B).card = 0 by omega))
  have ha := one_le_ncomp (fun e he => hne e (hsub (mem_union_left _ he))) hA
  have hb := one_le_ncomp (fun e he => hne e (hsub (mem_union_right _ he))) hB
  rw [ncomp_union_of_disjoint hd] at h1
  omega

theorem Critical.component (h : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hc : C ∈ comps H) : Critical C := by
  obtain ⟨hsub, hclosed⟩ := isClosedIn_of_mem_comps hc
  have hd : Disjoint (verts C) (verts (H \ C)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx'
    obtain ⟨he, he'⟩ := mem_sdiff.mp he
    exact he' (hclosed _ he (not_disjoint_iff.mpr ⟨x,hxe,hx⟩))
  have hC : ∀ e ∈ C, e.Nonempty := fun e he => hne e (hsub he)
  have hK : ∀ e ∈ H \ C, e.Nonempty := fun e he => hne e (mem_sdiff.mp he).1
  have hsum := tau_union_of_disjoint hC hK hd
  rw [union_sdiff_of_subset hsub] at hsum
  intro f hf
  have hm : C.erase f ∪ (H \ C) ⊆ H.erase f := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_erase.mpr ⟨(mem_erase.mp he).1, hsub (mem_erase.mp he).2⟩
    · obtain ⟨he, he'⟩ := mem_sdiff.mp he
      exact mem_erase.mpr ⟨fun heq => he' (heq.symm ▸ hf), he⟩
  have ht := tau_mono (fun e he => hne e (mem_of_mem_erase he)) hm
  rw [tau_union_of_disjoint (fun e he => hC e (mem_of_mem_erase he)) hK
    (hd.mono_left (verts_mono (erase_subset _ _)))] at ht
  have := h f (hsub hf)
  omega

/-- All links from components of K are removed edges. -/
theorem surviving_links (H K : System α) :
    (comps K).biUnion (links H) ⊆ H \ K := by
  intro e he
  obtain ⟨C, hc, he⟩ := mem_biUnion.mp he
  obtain ⟨he, x, hx⟩ := mem_filter.mp he
  obtain ⟨he, he'⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨he, fun hk => he' ((isClosedIn_of_mem_comps hc).2 e hk
    (not_disjoint_iff.mpr ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩))⟩

/-- Strict matching at unit capacity bounds the number of surviving pieces
in *any* critical proper subsystem, including the empty subsystem. -/
theorem Critical.piece_count (h : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hc : Connected H) (hs : K ⊂ H) (hk : Critical K) :
    (comps K).card + K.card < H.card := by
  have hlt := card_lt_card hs
  rcases (comps K).eq_empty_or_nonempty with he | he
  · rw [he, card_empty, zero_add]
    exact hlt
  have hK : ∀ e ∈ K, e.Nonempty := fun e he => hne _ (hs.1 he)
  have hmatch := strict_matching hc hne h (comps K) (fun _ => 1) he
    (fun C hC => ⟨nonempty_of_mem_comps hC,
      lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hs⟩)
    (fun _ ha _ hb hne' => disjoint_verts_of_comps ha hb hne')
    (fun C hC => (hk.component hK hC).capacity_one
      (fun e he => hK e ((isClosedIn_of_mem_comps hC).1 he)) H)
  have hbound := hmatch.trans_le (card_le_card (surviving_links H K))
  rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hs.1] at hbound
  omega

/-- Liu, §2.1, corollary to Lemma 3. The number of points is unrestricted,
and all nonempty edge sizes are allowed. -/
theorem Critical.twice_tau (h : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hc : Connected H) : 2 * tau H ≤ H.card + 1 := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    obtain ⟨e, he⟩ := hc.1
    obtain ⟨x,hx⟩ := hne e he
    have hs : del H {x} ⊂ H := by
      refine ⟨filter_subset _ _, fun h' => ?_⟩
      exact disjoint_left.mp (mem_filter.mp (h' he)).2 hx (mem_singleton_self _)
    obtain ⟨K,hK,heq,hk⟩ := reduce_critical
      (H := del H {x}) (fun g hg => hne _ (hs.1 hg))
    have hkh : K ⊂ H := lt_of_le_of_lt hK hs
    have hkn : ∀ g ∈ K, g.Nonempty := fun g hg => hne g (hkh.1 hg)
    have hs' := h.piece_count hne hc hkh hk
    have hu := tau_le_tau_del_add_one hne x
    have ht : ∑ C ∈ comps K, 2 * tau C ≤ ∑ C ∈ comps K, (C.card + 1) := by
      apply sum_le_sum
      intro C hC
      have hsub := (isClosedIn_of_mem_comps hC).1
      exact ih _ (lt_of_le_of_lt hsub hkh) (hk.component hkn hC)
        (fun g hg => hkn g (hsub hg)) (component_connected hkn hC)
    rw [← mul_sum, ← tau_eq_sum_comps hkn, sum_add_distrib, sum_card_comps hkn,
      sum_const, smul_eq_mul, mul_one] at ht
    omega

end JSP621

namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H A B : System α}

theorem union_bound (hne : ∀ e ∈ A ∪ B, e.Nonempty) :
    tau (A ∪ B) ≤ tau A + tau B := by
  obtain ⟨T, ht, -⟩ := exists_tauSet (E := A) (fun e he => hne e (mem_union_left _ he))
  obtain ⟨U, hu, -⟩ := exists_tauSet (E := B) (fun e he => hne e (mem_union_right _ he))
  have hv : IsTransversal (A ∪ B) (T ∪ U) := by
    intro e he
    exact (mem_union.mp he).elim (isTransversal_mono subset_union_left ht.1 e)
      (isTransversal_mono subset_union_right hu.1 e)
  rw [← ht.2, ← hu.2]
  exact (tau_le_card hv).trans (card_union_le _ _)

/-- Every proper subfamily has strictly lower cover number. -/
theorem Critical.strict_drop (h : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (ha : A ⊂ H) : tau A < tau H := by
  obtain ⟨f, hf⟩ := sdiff_nonempty.mpr ha.2
  obtain ⟨hf, hf'⟩ := mem_sdiff.mp hf
  have hs : A ⊆ H.erase f := by
    intro e he
    exact mem_erase.mpr ⟨fun heq => hf' (heq ▸ he), ha.1 he⟩
  exact lt_of_le_of_lt (tau_mono (fun e he => hne e (mem_of_mem_erase he)) hs) (h _ hf)

/-- If x is the only possible shared point, deleting it on one side
separates the surviving edges of that side from the entire other side. -/
private theorem one_sided (h : Critical (A ∪ B)) (hne : ∀ e ∈ A ∪ B, e.Nonempty)
    (hd : Disjoint A B) {x : α} (hx : x ∈ verts A)
    (hsep : ∀ y ∈ verts A, y ∈ verts B → y = x) :
    tau (del A {x}) + tau B < tau (A ∪ B) := by
  have hs : del A {x} ⊆ A := filter_subset _ _
  have hsub : del A {x} ∪ B ⊂ A ∪ B := by
    refine ⟨union_subset_union hs (Subset.refl _), ?_⟩
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hx
    intro hh
    rcases mem_union.mp (hh (mem_union_left B hf)) with hm | hm
    · exact disjoint_left.mp (mem_filter.mp hm).2 hxf (mem_singleton_self _)
    exact disjoint_left.mp hd hf hm
  have hv : Disjoint (verts (del A {x})) (verts B) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    have he := hsep y (verts_mono hs hy) hy'
    obtain ⟨e, he', hye⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (mem_filter.mp he').2 hye (mem_singleton.mpr he)
  have ht := h.strict_drop hne hsub
  rw [tau_union_of_disjoint (fun e he => hne e (mem_union_left _ (hs he)))
    (fun e he => hne e (mem_union_right _ he)) hv] at ht
  exact ht

/-- No cut vertex in a connected critical system (Liu §2.1). This holds
without any degree, uniformity, sparsity or exceptional-edge restriction. -/
theorem Critical.cutFree (h : Critical H) (hne : ∀ e ∈ H, e.Nonempty)
    (hc : Connected H) : CutFree H := by
  refine ⟨hc.1, ?_⟩
  intro A B ha hb hd hu
  obtain ⟨x,hx⟩ := card_pos.mp (hc.2 A B ha hb hd hu)
  subst H
  by_contra! hsmall
  have hsep : ∀ y ∈ verts A, y ∈ verts B → y = x := fun y hy hy' =>
    card_le_one.mp (by omega : (verts A ∩ verts B).card ≤ 1) _ (mem_inter.mpr ⟨hy,hy'⟩) _ hx
  have hu1 := one_sided h hne hd (mem_inter.mp hx).1 hsep
  have hu2 := one_sided (A := B) (B := A) (by rw [union_comm]; exact h)
    (by rw [union_comm]; exact hne) hd.symm (mem_inter.mp hx).2
    (fun y hy hy' => hsep y hy' hy)
  rw [union_comm B A] at hu2
  have h1 := union_bound hne
  have h2 := tau_le_tau_del_add_one hne x
  have he : del (A ∪ B) {x} = del A {x} ∪ del B {x} := by
    unfold del
    rw [filter_union]
  have h3 : tau (del (A ∪ B) {x}) ≤ tau (del A {x}) + tau (del B {x}) := by
    rw [he]
    apply union_bound
    rw [← he]
    exact fun e hm => hne e (mem_filter.mp hm).1
  omega

end JSP621
