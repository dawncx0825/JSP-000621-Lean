module
public import JSP621.MarkedPair

/-!
Deletion through all marked edges. Once every marked edge has been
hit, every residual component belongs to the ordinary class, so the
original numerical induction on smaller systems applies. Link counts
and degree sums do not require linearity of the marked triples.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K O J : System α} {P : Finset (Occ α)}

theorem Marked.nonempty (h : Marked O H) : ∀ e ∈ H, e.Nonempty :=
  fun e he => card_pos.mp (by rw [h.triples e he]; decide)

theorem charge_value (O H : System α) :
    value (charge O) H + (H \ O).card = value unitCost H := by
  have he : (∑ e ∈ H, (charge O e : ℤ)) = (∑ _e ∈ H, (2 : ℤ)) + (H \ O).card := by
    have aux : ∀ e, (charge O e : ℤ) = 2 + if e ∉ O then 1 else 0 := by
      intro e
      by_cases h : e ∈ O <;> simp [charge,h]
    simp_rw [aux]
    rw [sum_add_distrib,← sum_filter]
    have hs : H.filter (· ∉ O) = H \ O := by ext; simp
    simp [hs]
  unfold value unitCost
  rw [he]
  push_cast
  omega

theorem triple_lost_budget (ha : ∀ e ∈ H, e.card = 3) (sub : K ⊆ H) :
    (incidences H K).card + (∑ x ∈ verts H \ verts K, deg H x) =
      3 * (H \ K).card := by
  have h : ∀ x ∈ verts H \ verts K, deg H x = deg (H \ K) x := by
    intro x hx
    unfold deg
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun hk =>
        (mem_sdiff.mp hx).2 (mem_verts_of_mem hk hxe)⟩,hxe⟩
    intro he
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  unfold incidences
  rw [incidence_degree, sum_congr rfl h, add_comm, sum_sdiff (verts_mono sub),
    sum_deg_over (verts_mono (show H \ K ⊆ H from sdiff_subset)),
    sum_congr rfl (show ∀ e ∈ H \ K, e.card = 3 from fun e he => ha _ (mem_sdiff.mp he).1),
    sum_const,smul_eq_mul,mul_comm]

/-- In a critical system satisfying the numerical induction hypothesis,
every deletion pays for the points lost and their full degrees. The
reserve b may be chosen separately in each surviving component. -/
theorem Marked.budget (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (ok : K ⊆ O)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (sub : K ⊂ H) (ck : Critical K)
    (b : System α → ℕ) (hb : ∀ C ∈ comps K, b C ≤ 1)
    (hb' : ∀ C ∈ comps K, b C = 1 → Free H C) :
    excess (value (charge O) H) (amount H P) + 2 * (H \ O).card +
      4 * ((verts H \ verts K).card : ℤ) +
      (∑ x ∈ verts H \ verts K, deg H x : ℕ) + (∑ C ∈ comps K, b C : ℕ) <
      18 * ((tau H : ℤ) - tau K) := by
  have hkn := (h.ordinary.1.mono ok).edges_nonempty
  have co := h.co
  have cr := h.cr
  have ih : ∀ D ⊆ K, Critical D → Connected D → Core unitCost O D := by
    intro D hd rd cd
    have lt : size K < size J := by have := size_strict sub; omega
    exact (ClassRestriction (hd.trans ok)).mpr ((ClassRestriction hd).mp
      (first.smaller K (h.ordinary.sub ok) lt D hd rd cd))
  have hloc : ∀ C ∈ comps K, ∃ Q, Family O C Q ∧
      ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C + b C ≤
        (amount H Q : ℤ) + c + (incidences H C).card := by
    intro C hc
    have s : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 sub
    have ss := (isClosedIn_of_mem_comps hc).1
    have a := h.ordinary.1.mono (ss.trans ok)
    have r := ck.component hkn hc
    have d := component_connected hkn hc
    obtain ⟨Q,hq⟩ := exists_maximizing O C
    refine ⟨Q,hq.1,weak_piece unitCost co h.nonempty cr s d.1 r
      (ih C ss r d) hq (fun pos => weak_intact unitCost (fun _ _ => le_rfl)
        d a.edges_nonempty r (fun e he => (a.1.card3 e he).le) pos
        (fun B hs => ih B (hs.1.trans ss)) Q hq.1) (hb C hc) ?_⟩
    intro eq
    obtain ⟨p,hm,free⟩ := hb' C hc eq
    exact ⟨p,hm,fun a h => free a ⟨(hq.1.1 a h).2.1.trans s.1,(hq.1.1 a h).2⟩⟩
  choose! Q hQ using hloc
  choose! c loc using fun C hC => (hQ C hC).2
  have hsum := sum_le_sum (s := comps K) (fun C hc => (loc C hc).2)
  simp only [sum_add_distrib, ← mul_sum, value_sum unitCost hkn, ← Nat.cast_sum] at hsum
  have hcap : (∑ C ∈ comps K, c C) < (H \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr sub.2)
    exact (strict_matching co h.nonempty cr _ c he
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 sub⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun _ hC => (loc _ hC).1.capacity)).trans_le (card_le_card (surviving_links H K))
  obtain ⟨hf,he⟩ := join_families (Q := Q) sub.1 (fun _ hc => (hQ _ hc).1)
  have hmax := hp.2.2 _ hf
  rw [he] at hmax
  have := triple_lost_budget h.triples sub.1
  have := positions_bound H K
  have := card_sdiff_add_card_eq_card sub.1
  have := card_sdiff_add_card_eq_card (verts_mono sub.1)
  have cost := charge_value O H
  unfold excess
  rw [ordinary_value] at hsum cost
  omega

/-- The reserve is strict unless every surviving neighbor of a removed
edge has degree at least three in the original family. -/
theorem Marked.delete (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (hp : Maximizing O H P) {X : Finset α} (hit : ∀ e ∈ H \ O, (e ∩ X).Nonempty)
    (hx : X ⊆ verts H)
    (hn : X.Nonempty) (ht : tau H ≤ tau (del H X) + 1) :
    excess (value (charge O) H) (amount H P) + 2 * (H \ O).card + 4 * X.card + (∑ x ∈ X, deg H x : ℕ) ≤ 17 ∧
    (excess (value (charge O) H) (amount H P) + 2 * (H \ O).card + 4 * X.card + (∑ x ∈ X, deg H x : ℕ) = 17 →
      ∀ e ∈ H, (e ∩ X).Nonempty → ∀ z ∈ e, z ∉ X → 3 ≤ deg H z) := by
  classical
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (H := del H X)
    (fun e he => h.nonempty e ((del_subset H X) he))
  have ok : K ⊆ O := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp (hk he)
    by_contra n
    obtain ⟨x,hx⟩ := hit e (mem_sdiff.mpr ⟨he,n⟩)
    exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have s : K ⊂ H := lt_of_le_of_lt hk (del_ssubset hx hn)
  let b : System α → ℕ := fun C => if Free H C then 1 else 0
  have hb := h.budget first small ok hp s ck b
    (by intro C _; unfold b; split <;> decide) (by intro C _; simp [b])
  have sub : X ⊆ verts H \ verts K := (removed_subset hx).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  have hd := sum_le_sum_of_subset (f := deg H) sub
  refine ⟨by omega,?_⟩
  intro eq e he hmeet z hz hzx
  have hxt := eq_of_subset_of_card_le sub (by omega)
  have hem : e ∉ K := fun h' => not_disjoint_iff.mpr
    (by obtain ⟨x,hx⟩ := hmeet; exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
    (mem_filter.mp (hk h')).2
  have hv : z ∈ verts K := by
    by_contra neg
    rw [hxt] at hzx
    exact hzx (mem_sdiff.mpr ⟨mem_verts_of_mem he hz,neg⟩)
  let C := compOf K z
  have hc : C ∈ comps K := mem_comps.mpr ⟨z,hv,rfl⟩
  have cs := (isClosedIn_of_mem_comps hc).1
  have cb : b C ≤ ∑ D ∈ comps K, b D :=
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hc
  by_contra! low
  have hf : Free H C := by
    refine ⟨⟨e,z⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,fun hg => hem (cs hg)⟩,
      mem_inter.mpr ⟨hz,mem_verts_compOf hv⟩⟩,?_⟩
    intro a ha hz'
    have h1 : 2 ≤ deg C z := ha.degree hz'
    have h2 : C ⊆ H.erase e := fun f hf =>
      mem_erase.mpr ⟨fun e' => hem (e' ▸ cs hf),s.1 (cs hf)⟩
    have := E757.deg_mono h2 z
    have := E757.deg_erase_add_one he hz
    omega
  have : b C = 1 := by simp [b,hf]
  omega

variable {x y : α}

/-- An incompatible pair costs at most one to delete, even when the
marked edges make the ambient system nonlinear. -/
theorem Marked.incomp_drop (h : Marked O H) (hi : Incomp H x y) :
    tau H ≤ tau (del H {x,y}) + 1 := by
  obtain ⟨T,ht,_⟩ := exists_tauSet (E := del H {x,y})
    (fun _ he => h.nonempty _ ((del_subset H _) he))
  have htr : IsTransversal H ({x,y} ∪ T) := transversal_del_extend ht.1
  have := tau_le_card htr
  have := card_union_le ({x,y} : Finset α) T
  have := card_insert_le x {y}
  rw [card_singleton] at this
  have := ht.2
  by_contra! bad
  exact hi _ ⟨htr,by omega⟩ ⟨by simp,by simp⟩

theorem Marked.vertex (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (hp : Maximizing O H P) (hit : ∀ e ∈ H \ O, x ∈ e) :
    excess (value (charge O) H) (amount H P) + deg H x ≤ 11 ∧
      (excess (value (charge O) H) (amount H P) + deg H x = 11 →
        ∀ e ∈ H, x ∈ e → ∀ z ∈ e, x ≠ z → 3 ≤ deg H z) := by
  obtain ⟨e,he⟩ := h.used
  have hx := mem_verts_of_mem (mem_sdiff.mp he).1 (hit e he)
  have hd := h.delete first small hp (X := {x}) (fun e hm =>
    ⟨x,mem_inter.mpr ⟨hit _ hm,by simp⟩⟩) (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (tau_le_tau_del_add_one h.nonempty x)
  rw [card_singleton,sum_singleton] at hd
  have := h.used.card_pos
  refine ⟨by omega,?_⟩
  intro eq e he hx z hz ne
  exact hd.2 (by omega) e he ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩ z hz (by simp [ne.symm])

theorem Marked.pair_bound (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (hp : Maximizing O H P) (hit : ∀ e ∈ H \ O, x ∈ e ∨ y ∈ e)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y) (hi : Incomp H x y) :
    excess (value (charge O) H) (amount H P) + 2 * (H \ O).card + deg H x + deg H y ≤ 9 ∧
    (excess (value (charge O) H) (amount H P) + 2 * (H \ O).card + deg H x + deg H y = 9 →
      ∀ e ∈ H, x ∈ e → ∀ z ∈ e, z ≠ x → z ≠ y → 3 ≤ deg H z) := by
  have hd := h.delete first small hp (X := {x,y}) (by
    intro e he
    rcases hit e he with hx|hy
    · exact ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩
    exact ⟨y,mem_inter.mpr ⟨hy,by simp⟩⟩)
    (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty _ _) (h.incomp_drop hi)
  rw [card_pair ne,sum_pair ne] at hd
  refine ⟨by omega,?_⟩
  intro eq e he hx z hz nx ny
  exact hd.2 (by omega) e he ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩ z hz (by simp [nx,ny])

/-- A point meeting all marked edges cannot be a leaf. Otherwise two
other points on its triple would each force a tight two-point deletion,
and each such tie forces the other point to have degree at least three. -/
theorem Marked.nonleaf (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (bad : ¬ Mild O H) (hit : ∀ e ∈ H \ O, x ∈ e) : 2 ≤ deg H x := by
  obtain ⟨P,hp⟩ := exists_maximizing O H
  have hg : 4 < excess (value (charge O) H) (amount H P) :=
    lt_of_not_ge fun le => bad ⟨P,hp,le⟩
  obtain ⟨e,hem⟩ := h.used
  have he := (mem_sdiff.mp hem).1
  have hx := hit e hem
  have hv := mem_verts_of_mem he hx
  by_contra! low
  have dx : deg H x = 1 := by have := one_le_deg hv; omega
  have h2 : (e.erase x).card = 2 := by rw [card_erase_of_mem hx,h.triples e he]
  obtain ⟨y,z,nyz,hyz⟩ := card_eq_two.mp h2
  have hy := mem_erase.mp (show y ∈ e.erase x by rw [hyz]; simp)
  have hz := mem_erase.mp (show z ∈ e.erase x by rw [hyz]; simp)
  have by' := h.pair_bound first small hp (fun e h => Or.inl (hit e h)) hv
    (mem_verts_of_mem he hy.2) hy.1.symm (leaf_incomp dx he hx hy.2 hy.1.symm)
  have bz := h.pair_bound first small hp (fun e h => Or.inl (hit e h)) hv
    (mem_verts_of_mem he hz.2) hz.1.symm (leaf_incomp dx he hx hz.2 hz.1.symm)
  have := one_le_deg (mem_verts_of_mem he hy.2)
  have := h.used.card_pos
  have := by'.2 (by omega) e he hx z hz.2 hz.1 nyz.symm
  omega

theorem Marked.pair (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (bad : ¬ Mild O H) (hit : ∀ e ∈ H \ O, x ∈ e ∨ y ∈ e)
    (hx : x ∈ verts H) (hy : y ∈ verts H) : CanPrescribe H {x,y} := by
  by_cases ne : x = y
  · subst y
    obtain ⟨T,ht,hm⟩ := h.cr.available h.nonempty hx
    exact ⟨T,ht,by simpa using hm⟩
  obtain ⟨P,hp⟩ := exists_maximizing O H
  have hg : 4 < excess (value (charge O) H) (amount H P) :=
    lt_of_not_ge fun le => bad ⟨P,hp,le⟩
  by_contra neg
  have hi : Incomp H x y := fun T ht hm =>
    neg ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have hh := (h.pair_bound first small hp hit hx hy ne hi).1
  have := h.used.card_pos
  have := one_le_deg hx
  have := one_le_deg hy
  obtain ⟨e,he⟩ := card_eq_one.mp (show (H \ O).card = 1 by omega)
  rcases hit e (by rw [he]; simp) with hxe|hye
  · have := h.nonleaf first small bad (x := x) (by simp [he,hxe])
    omega
  have := h.nonleaf first small bad (x := y) (by simp [he,hye])
  omega

theorem Marked.vertex_pair (h : Marked O H) (first : FirstQ J) (small : size H + 26 < size J)
    (bad : ¬ Mild O H) (hit : ∀ e ∈ H \ O, x ∈ e)
    (hy : y ∈ verts H) : CanPrescribe H {x,y} := by
  obtain ⟨e,he⟩ := h.used
  exact h.pair first small bad (fun e he => Or.inl (hit e he))
    (mem_verts_of_mem (mem_sdiff.mp he).1 (hit e he)) hy

end JSP621.Score
