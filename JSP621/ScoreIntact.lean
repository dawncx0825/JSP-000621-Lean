module
public import JSP621.ScoreInterior

/-!
Liu §3.1, a single intact block. When testing an unavailable exterior
point, the proof needs the score and Lemma 5 data only for reductions
that preserve the full cost of the exterior. This avoids any induction
assumption on systems obtained by inserting or relabeling edges.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {k : Fin 3} {g : ℕ → α}

/-- Exact numerical contradiction for an equal-cost residual that loses
an eighth vertex. For nonempty K one unit is saved by the component count.
For empty K its vanishing potential contradicts the lower bound directly. -/
theorem eight_impossible (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hk : K ⊆ del H (inside g)) (ht : tau H = tau K + 3)
    (hv : (verts K).card + 8 ≤ (verts H).card)
    (r : System α → ℕ) (hscore : (∑ C ∈ comps K, (r C : ℤ)) + 2 ≤ 2 * value w H)
    (hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2 * value w C + 1 ≤ (r C : ℤ) + c + (incidences H C).card) : False := by
  have hbud := block_budget h3 hg hb hk
  have hsub := hk.trans (del_subset H _)
  have hstrict : K ⊂ H := by
    refine ⟨hsub,fun h => ?_⟩
    have := card_le_card (verts_mono h)
    omega
  have hagg := aggregate w hc hne crit hstrict r hloc
  have hg' := value_gain w hw hsub hv ht
  rcases K.eq_empty_or_nonempty with he | he
  · subst K
    have hz : value w ∅ = 0 := by simp [value,tau_empty,verts]
    have hpos : 0 ≤ ∑ C ∈ comps (∅ : System α), (r C : ℤ) := by positivity
    have := card_sdiff_add_card_eq_card hsub
    have hm := card_le_card hb
    unfold edges at hm
    rw [card_image_of_injOn (labels_inj hg k),(incidence k).1] at hm
    rw [card_empty] at this
    omega
  · have hp := one_le_ncomp (fun _ h => hne _ (hsub h)) he
    rw [ncomp_eq_card_comps] at hp
    omega

/-- Conditional on transferred score and the local bounds from
`piece_slots` for critical reductions of the exterior, every exterior
vertex occurs in an exterior minimum. -/
theorem exterior_available (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (h0 : (contacts H k g).card = 0)
    (hsmall : ∀ K ⊆ del H (inside g), Critical K →
      tau K = tau (del H (inside g)) → ∃ r : System α → ℕ,
        (∑ C ∈ comps K, (r C : ℤ)) + 2 ≤ 2 * value w H ∧
        ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
          2 * value w C + 1 ≤ (r C : ℤ) + c + (incidences H C).card)
    (x : α) (hx : x ∈ verts H \ inside g) : Available (del H (inside g)) x := by
  by_contra hbad
  let R := del H (inside g)
  have hn : ∀ e ∈ R, e.Nonempty := fun e he => hne e ((del_subset H _) he)
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hbad ⟨T,hT,hm⟩)
  obtain ⟨K,hk,heq,hcrit⟩ := reduce_critical (H := del R {x})
    (fun e he => hn _ ((del_subset R _) he))
  have hs := hk.trans (del_subset R {x})
  have htau := heq.trans ht
  obtain ⟨r,hr,hloc⟩ := hsmall K hs hcrit htau
  have hdrop : tau H = tau K + 3 := by
    rw [htau]
    exact drop crit hne hg hb (by omega)
  have hsub := insert_subset (mem_sdiff.mp hx).1 (interior_support hb)
  have h8 : (insert x (inside g)).card = 8 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have he : del R {x} = del H (insert x (inside g)) := by
    ext e
    simp [R,del,and_comm,and_left_comm]
  have hv : (verts K).card + 8 ≤ (verts H).card := by
    rw [he] at hk
    have := card_le_card (verts_mono hk)
    have := card_verts_eq_del hsub
    omega
  exact eight_impossible w hw hc hne crit h3 hg hb hs hdrop hv r hr hloc

/-- With an available exterior, the pair assertion is unconditional.
This also covers prescribing two interior points of the same block. -/
theorem intact_pair (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (h0 : (contacts H k g).card = 0)
    (hav : ∀ z ∈ verts H \ inside g, Available (del H (inside g)) z)
    {x y : α} (hx : x ∈ inside g) (hy : y ∈ verts H) :
    CanPrescribe H {x,y} := by
  have hdrop := drop crit hne hg hb (by omega)
  have hsplit : ∀ e ∈ H, e ∈ edges k g ∨ e ∈ del H (inside g) := by
    intro e he
    by_cases hb' : e ∈ edges k g
    · exact Or.inl hb'
    refine Or.inr (mem_filter.mpr ⟨he,disjoint_left.mpr ?_⟩)
    intro z hz hm
    have hpos : (⟨e,z⟩ : Position α) ∈ contacts H k g :=
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,hb'⟩,mem_inter.mpr ⟨hz,hm⟩⟩
    rw [card_eq_zero.mp h0] at hpos
    exact notMem_empty _ hpos
  have hjoin : ∀ T U : Finset α, T.card ≤ 3 → IsTauSet (del H (inside g)) U →
      IsTransversal (edges k g) (T ∪ U) → x ∈ T → y ∈ T ∪ U → CanPrescribe H {x,y} := by
    intro T U hsize hU hT hx' hy'
    have hhit : IsTransversal H (T ∪ U) := by
      intro e he
      exact (hsplit e he).elim (hT e) (isTransversal_mono subset_union_right hU.1 e)
    refine ⟨T ∪ U,⟨hhit,?_⟩,insert_subset (mem_union_left _ hx') (singleton_subset_iff.mpr hy')⟩
    have := tau_le_card hhit
    have := card_union_le T U
    have := hU.2
    omega
  by_cases hy' : y ∈ inside g
  · obtain ⟨z,hz,T,-,hsize,hxT,hyT,htr⟩ := prescribe_two k g hx hy'
    obtain ⟨U,hU,hzU⟩ := hav z (end_support hb hg hz)
    exact hjoin T U hsize hU (isTransversal_mono
      (insert_subset (mem_union_right _ hzU) subset_union_left) htr) hxT (mem_union_left _ hyT)
  obtain ⟨U,hU,hyU⟩ := hav y (mem_sdiff.mpr ⟨hy,hy'⟩)
  obtain ⟨T,-,hsize,hxT,htr⟩ := prescribe k g hx
  exact hjoin T U hsize hU (isTransversal_mono subset_union_left htr) hxT (mem_union_right _ hyU)

end JSP621.Score
