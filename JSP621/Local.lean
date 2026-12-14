module

public import JSP621.Reduction
public import JSP621.Critical

/-! A direct reduction for the weak 4n target. All edges here are ordinary.
We need only one high-degree deletion and use actual capacities, with a
weaker local charge than Liu (5.1). The local charge is NOT established. -/

@[expose] public section

namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H K : System α}

/-- Every deleted triple has three positions. The d positions at x are lost. -/
theorem positions_after_deletion (ha : InA H) {x : α} (hk : K ⊆ del H {x}) :
    (∑ C ∈ comps K, (Packing.positions (H \ K) (verts C)).card) + deg H x ≤
      3 * (H \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint verts :=
    fun _ ha _ hb hne => disjoint_verts_of_comps ha hb hne
  rw [← card_biUnion (Packing.disjoint_positions (H \ K) dis)]
  let A := Packing.positions (H \ K) (verts K)
  let D := H.filter (x ∈ ·)
  let f : Finset α → (Σ _ : Finset α, α) := fun e => ⟨e,x⟩
  have nx : x ∉ verts K := by
    intro hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (mem_filter.mp (hk he)).2 hxe (mem_singleton_self x)
  have sub : (comps K).biUnion (fun C => Packing.positions (H \ K) (verts C)) ⊆ A := by
    intro p hp
    obtain ⟨C, hc, h⟩ := mem_biUnion.mp hp
    exact Packing.positions_subset _ (verts_mono (isClosedIn_of_mem_comps hc).1) h
  have ds : Disjoint A (D.image f) := by
    apply disjoint_left.mpr
    intro p hp hd
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd
    exact nx (mem_inter.mp (mem_sigma.mp hp).2).2
  have sub' : A ∪ D.image f ⊆ (H \ K).sigma id := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨he,hx⟩ := mem_sigma.mp hp
      exact mem_sigma.mpr ⟨he,(mem_inter.mp hx).1⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,fun h => nx (mem_verts_of_mem h hx)⟩,hx⟩
  have h := card_le_card sub'
  have inj : Function.Injective f := fun _ _ he => congrArg Sigma.fst he
  rw [card_union_of_disjoint ds, card_image_of_injective _ inj, card_sigma,
    sum_congr rfl (show ∀ e ∈ H \ K, (id e).card = 3 from
      fun e he => ha.1.card3 e (mem_sdiff.mp he).1), sum_const, smul_eq_mul, mul_comm] at h
  exact le_trans (Nat.add_le_add_right (card_le_card sub) _) h

/-- A usable local charge. The extra half-unit per slot over (5.1) is
possible because a failure of the weak target has P at least five. -/
def Affordable (H C : System α) : Prop :=
  ∃ c : ℕ, HasCapacity H C c ∧
    27 * tau C ≤ 6 * (verts C).card + 6 * C.card +
      (Packing.positions (H \ C) (verts C)).card + 2 * c

lemma component_positions {C : System α} (hc : C ∈ comps K) :
    Packing.positions (H \ C) (verts C) ⊆ Packing.positions (H \ K) (verts C) := by
  intro p hp
  obtain ⟨he,hx⟩ := mem_sigma.mp hp
  obtain ⟨hh,hn⟩ := mem_sdiff.mp he
  exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hh,fun hk =>
    hn ((isClosedIn_of_mem_comps hc).2 _ hk (not_disjoint_iff.mpr
      ⟨p.2,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩))⟩,hx⟩

theorem local_deletion (ha : InA H) (cr : Critical H) (co : Connected H)
    {x : α} (hx : x ∈ verts H) (hk : K ⊆ del H {x}) (tk : tau K = tau (del H {x}))
    (aff : ∀ C ∈ comps K, Affordable H C) :
    27 * tau H + (H \ K).card + deg H x ≤ 6 * (verts H).card + 6 * H.card + 19 := by
  have ss : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  have hn := (ha.mono ss.1).edges_nonempty
  unfold Affordable at aff
  choose! c hcap using aff
  have slots : (∑ C ∈ comps K, c C) < (H \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|he
    · rw [he, sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr ss.2)
    exact (strict_matching co ha.edges_nonempty cr (comps K) c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 ss⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun _ hc => (hcap _ hc).1)).trans_le (card_le_card (surviving_links H K))
  have hsum : ∑ C ∈ comps K, 27 * tau C ≤ ∑ C ∈ comps K,
      (6 * (verts C).card + 6 * C.card + (Packing.positions (H \ K) (verts C)).card + 2 * c C) :=
    sum_le_sum fun C hc => (hcap C hc).2.trans (by
      have := card_le_card (component_positions (H := H) hc)
      omega)
  simp only [sum_add_distrib, ← mul_sum, ← tau_eq_sum_comps hn,
    sum_card_verts_comps hn, sum_card_comps hn] at hsum
  have hp := positions_after_deletion ha hk
  have ht := tau_le_tau_del_add_one ha.edges_nonempty x
  have hv := card_le_card (verts_mono hk)
  have hv' := card_verts_del hx
  have he := card_sdiff_add_card_eq_card ss.1
  omega

theorem expensive_piece [Infinite α] (ha : InA H) (hs : Sparse H)
    (cr : Critical H) (co : Connected H) (bad : 4 * (verts H).card < 9 * tau H) :
    ∃ C ⊂ H, Connected C ∧ Critical C ∧ ¬ Affordable H C := by
  have hi := sparse_inequality ha hs
  have hm := sparse_count ha hs co.1
  have ex : ∃ x ∈ verts H, 3 ≤ deg H x := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := deg H) (g := fun _ => 2)
      (fun x hx => Nat.le_of_lt_succ (hu x hx))
    rw [sum_deg_eq ha.1, sum_const, smul_eq_mul] at hd
    omega
  obtain ⟨x,hx,hd⟩ := ex
  have hne := (ha.mono (del_subset H {x})).edges_nonempty
  obtain ⟨K,hk,ht,ck⟩ := reduce_critical hne
  have hn := (ha.mono (hk.trans (del_subset H {x}))).edges_nonempty
  by_contra! neg
  have aff : ∀ C ∈ comps K, Affordable H C := fun C hc =>
    neg C (lt_of_le_of_lt ((isClosedIn_of_mem_comps hc).1.trans hk) (del_strict hx))
      (component_connected hn hc) (ck.component hn hc)
  have := local_deletion ha cr co hx hk ht aff
  have hc := card_le_card hk
  have he := card_eq_card_del_add_deg H x
  rw [card_sdiff_of_subset (hk.trans (del_subset H {x}))] at this
  omega

end JSP621

namespace JSP621
open E757 PA757 Finset Erdos757EightFifteenths
variable {α : Type*} [DecidableEq α] {H : System α}

/-- Minimize among subsets of the actual progression family. The new family
may omit a progression on its support, so the ambient AP input is retained. -/
theorem least_weak (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H) :
    ∃ K ⊆ H, 4 * (verts K).card < 9 * tau K ∧
      (∀ J ⊂ K, 9 * tau J ≤ 4 * (verts J).card) ∧ Critical K ∧ Connected K := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card
    · refine ⟨H,Subset.refl _,bad,mini,?_,?_⟩
      · intro e he
        have h := mini _ (erase_ssubset he)
        have := card_le_card (verts_mono (erase_subset e H))
        omega
      · by_contra hn
        have hsum : ∑ C ∈ comps H, 9 * tau C ≤ ∑ C ∈ comps H, 4 * (verts C).card := by
          apply sum_le_sum
          intro C hc
          have sub := (isClosedIn_of_mem_comps hc).1
          apply mini _ ⟨sub,?_⟩
          intro rev
          have := connected_component ha hc
          exact hn ((Finset.Subset.antisymm sub rev) ▸ this)
        rw [← mul_sum, ← mul_sum, ← tau_eq_sum_comps ha.edges_nonempty,
          sum_card_verts_comps ha.edges_nonempty] at hsum
        omega
    · push Not at mini
      obtain ⟨K,hk,hb⟩ := mini
      obtain ⟨J,hj,h⟩ := ih _ hk (ha.mono hk.1) hb
      exact ⟨J,hj.trans hk.1,h⟩

theorem weak_no_block (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    {k : Fin 3} {g : ℕ → α} (hg : Set.InjOn g ↑Block.interior)
    (hb : Block.edges k g ⊆ H) : ¬ Block.Exposed H k g := by
  intro hx
  have hv : Block.inside g ⊆ verts H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hmem : i ∈ (Block.base k).biUnion id := by
      rw [(Block.incidence k).2.1]
      exact mem_union_right _ hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)
  have h7 : (Block.inside g).card = 7 := by
    unfold Block.inside
    rw [card_image_of_injOn hg]
    decide
  have hs := del_ssubset hv (card_pos.mp (by omega))
  have hu := mini _ hs
  have hv' := card_le_card (removed_subset hv)
  rw [card_sdiff_of_subset (verts_mono hs.1)] at hv'
  obtain ⟨T,ht,_,hT⟩ := Block.cover_exposed hx
  obtain ⟨U,hu',_⟩ := exists_tauSet (ha.mono hs.1).edges_nonempty
  have htr := transversal_union hT hu'.1
  rw [sdiff_union_of_subset hs.1] at htr
  have := (tau_le_card htr).trans (card_union_le _ _)
  have := hu'.2
  omega

/-- No hypothesis about abstract systems is needed for this necessary condition.
In particular the smaller piece is already known to obey the weak estimate. -/
theorem local_obstruction (hn : ¬ Erdos757.Target) :
    ∃ (F : Finset ℝ) (H C : System ℝ), Is45 (F : Set ℝ) ∧ H ⊆ apEdges F ∧
      InA H ∧ Sparse H ∧ QFree H ∧ Critical H ∧ Connected H ∧
      4 * (verts H).card < 9 * tau H ∧ 47 ≤ (verts H).card ∧
      (∀ k g, Set.InjOn g ↑Block.interior → Block.edges k g ⊆ H → ¬ Block.Exposed H k g) ∧
      C ⊂ H ∧ Connected C ∧ Critical C ∧ 9 * tau C ≤ 4 * (verts C).card ∧
      ¬ Affordable H C := by
  obtain ⟨F,hF,hb,_,_,hv,_⟩ := counterexample_of_not_target hn
  obtain ⟨H,sub,bad,mini,cr,co⟩ :=
    least_weak (apEdges_inA hF) (by rw [hv]; exact hb)
  have ha := (apEdges_inA hF).mono sub
  have hs := sparse_subset (apEdges_sparse hF) sub
  obtain ⟨C,hc,c,r,n⟩ := expensive_piece ha hs cr co bad
  have h47 : 47 ≤ (verts H).card := by
    have := sparse_inequality ha hs
    have := sparse_count ha hs co.1
    omega
  exact ⟨F,H,C,hF,sub,ha,hs,(apEdges_QFree hF).mono sub,cr,co,bad,h47,
    fun _ _ hg he => weak_no_block ha bad mini hg he,hc,c,r,mini _ hc,n⟩
end JSP621
