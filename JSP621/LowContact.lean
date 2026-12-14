module
public import JSP621.ScoreTransfer
public import JSP621.Local

/-!
Selecting a high vertex next to a low vertex, and reserving an incidence
that cannot contribute to a restored block. These arguments only require
a decidable equality on the vertex type.
-/

@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H C K : System α}

/-- A connected system with vertices on both sides of the degree threshold
has an edge meeting both sides. -/
theorem mixed_edge (co : Connected H)
    (hi : ∃ x ∈ verts H, 3 ≤ deg H x)
    (lo : ∃ x ∈ verts H, deg H x ≤ 2) :
    ∃ x ∈ verts H, 3 ≤ deg H x ∧
      ∃ e ∈ H, x ∈ e ∧ ∃ y ∈ e, x ≠ y ∧ deg H y ≤ 2 := by
  classical
  let A := H.filter (fun e => ∃ x ∈ e, 3 ≤ deg H x)
  have sub : A ⊆ H := filter_subset _ _
  have ha : A.Nonempty := by
    obtain ⟨x,hx,h3⟩ := hi
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
    exact ⟨e,mem_filter.mpr ⟨he,x,hxe,h3⟩⟩
  have hx : ∃ y ∈ verts A, deg H y ≤ 2 := by
    obtain ⟨y,hy,h2⟩ := lo
    obtain ⟨e,he,hye⟩ := in_verts_iff.mp hy
    by_cases hm : e ∈ A
    · exact ⟨y,mem_verts_of_mem hm hye,h2⟩
    have hb : (H \ A).Nonempty := ⟨e,mem_sdiff.mpr ⟨he,hm⟩⟩
    have non := co.2 A (H \ A) ha hb disjoint_sdiff_self_right (union_sdiff_of_subset sub)
    obtain ⟨z,hz⟩ := card_pos.mp non
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨f,hf,hzf⟩ := in_verts_iff.mp hz'
    refine ⟨z,hz,?_⟩
    by_contra! h
    exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1,z,hzf,h⟩)
  obtain ⟨y,hy,h2⟩ := hx
  obtain ⟨e,he,hye⟩ := in_verts_iff.mp hy
  obtain ⟨he,x,hxe,h3⟩ := mem_filter.mp he
  exact ⟨x,mem_verts_of_mem he hxe,h3,e,he,hxe,y,hye,fun h => by subst y; omega,h2⟩

/-- Select a vertex for one deletion. Even in a finite ambient type,
strict matching gives the required high degree via 2τ ≤ m + 1. -/
theorem select_low_contact (ha : InA H) (hs : Sparse H) (co : Connected H)
    (cr : Critical H) (bad : 4 * (verts H).card < 9 * tau H) :
    ∃ x ∈ verts H, 3 ≤ deg H x ∧
      (deg H x = 3 → ∃ e ∈ H, x ∈ e ∧ ∃ y ∈ e, x ≠ y ∧ deg H y ≤ 2) := by
  have hm := sparse_count ha hs co.1
  have hh : ∃ x ∈ verts H, 3 ≤ deg H x := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := deg H) (g := fun _ => 2)
      (fun x hx => Nat.le_of_lt_succ (hu x hx))
    rw [sum_deg_eq ha.1, sum_const, smul_eq_mul] at hd
    have ht := cr.twice_tau ha.edges_nonempty co
    omega
  have hl : ∃ x ∈ verts H, deg H x ≤ 2 := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := fun _ => 3) (g := deg H) hu
    rw [sum_deg_eq ha.1, sum_const, smul_eq_mul] at hd
    omega
  obtain ⟨x,hx,hd,he⟩ := mixed_edge co hh hl
  exact ⟨x,hx,hd,fun _ => he⟩

/-- Injective labels retain the two distinct base edges at every
interior point, even inside a larger component. -/
theorem Score.Valid.degree {a : Score.Occ α} (hv : Score.Valid H C a)
    {y : α} (hy : y ∈ a.2) : 2 ≤ deg C y := by
  obtain ⟨_,hb,k,g,hg,he,hi⟩ := hv
  rw [he] at hb
  rw [hi] at hy
  obtain ⟨i,hii,rfl⟩ := mem_image.mp hy
  have hl := (Block.incidence k).2.2.2.2.2.2.1 i hii
  have hi' := (Score.labels_inj hg k).mono
    (coe_subset.mpr (filter_subset (fun e => i ∈ e) (Block.base k)))
  unfold Block.degree at hl
  rw [← card_image_of_injOn hi'] at hl
  refine hl.trans (card_le_card ?_)
  intro e he
  obtain ⟨b,hb',rfl⟩ := mem_image.mp he
  obtain ⟨hb',hib⟩ := mem_filter.mp hb'
  exact mem_filter.mpr ⟨hb (mem_image_of_mem _ hb'),mem_image_of_mem _ hib⟩

/-- If the full position budget is attained, *each* lost edge with an
off-center point supplies that exact incidence to a surviving component. -/
theorem missing_position_slack (ha : InA H) {x : α} (hk : K ⊆ del H {x})
    {e : Finset α} (he : e ∈ H \ K) {y : α} (hy : y ∈ e) (hne : x ≠ y)
    (miss : ∀ C ∈ comps K, (⟨e,y⟩ : Score.Position α) ∉ Score.incidences H C) :
    (∑ C ∈ comps K, (Score.incidences H C).card) + deg H x < 3 * (H \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint (Score.incidences H) := by
    intro A hA B hB hn
    exact disjoint_left.mpr fun _ hp hq =>
      disjoint_left.mp (disjoint_verts_of_comps hA hB hn) (Score.point_mem hp) (Score.point_mem hq)
  rw [← card_biUnion dis]
  let A := (comps K).biUnion (Score.incidences H)
  let D := H.filter (x ∈ ·)
  let f : Finset α → Score.Position α := fun a => ⟨a,x⟩
  have nx : x ∉ verts K := by
    intro hx
    exact disjoint_left.mp (disjoint_verts_del H {x}) (verts_mono hk hx) (mem_singleton_self x)
  have ds : Disjoint A (D.image f) := by
    apply disjoint_left.mpr
    intro p hp hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    obtain ⟨C,hc,hp⟩ := mem_biUnion.mp hp
    exact nx (verts_mono (isClosedIn_of_mem_comps hc).1 (Score.point_mem hp))
  have sub : A ∪ D.image f ⊆ (H \ K).sigma id := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨C,hc,hp⟩ := mem_biUnion.mp hp
      obtain ⟨hf,hz⟩ := mem_sigma.mp (component_positions (H := H) hc hp)
      exact mem_sigma.mpr ⟨hf,(mem_inter.mp hz).1⟩
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hp
    obtain ⟨ha',hxa⟩ := mem_filter.mp ha'
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨ha',fun h => nx (mem_verts_of_mem h hxa)⟩,hxa⟩
  have strict : A ∪ D.image f ⊂ (H \ K).sigma id := by
    refine ⟨sub,?_⟩
    intro h
    have hp := h (show (⟨e,y⟩ : Score.Position α) ∈ (H \ K).sigma id from
      mem_sigma.mpr ⟨he,hy⟩)
    rcases mem_union.mp hp with hA|hD
    · obtain ⟨C,hc,hp'⟩ := mem_biUnion.mp hA
      exact miss C hc hp'
    obtain ⟨a,_,ha'⟩ := mem_image.mp hD
    exact hne (congrArg (fun p : Score.Position α => p.2) ha')
  have h := card_lt_card strict
  have inj : Function.Injective f := fun _ _ he => congrArg Sigma.fst he
  rw [card_union_of_disjoint ds, card_image_of_injective _ inj, card_sigma,
    sum_congr rfl (show ∀ e ∈ H \ K, (id e).card = 3 from
      fun e he => ha.1.card3 e (mem_sdiff.mp he).1), sum_const, smul_eq_mul, mul_comm] at h
  exact h

theorem low_contact_or_slack (ha : InA H) {x : α} (hk : K ⊆ del H {x})
    (low : ∃ e ∈ H, x ∈ e ∧ ∃ y ∈ e, x ≠ y ∧ deg H y ≤ 2) :
    (∑ C ∈ comps K, (Score.incidences H C).card) + deg H x < 3 * (H \ K).card ∨
      ∃ C ∈ comps K, ∃ p ∈ Score.incidences H C, ∀ a, Score.Valid H C a → p.2 ∉ a.2 := by
  obtain ⟨e,he,hxe,y,hye,hne,hdy⟩ := low
  have hh : e ∉ K := fun h => disjoint_left.mp (mem_filter.mp (hk h)).2 hxe (mem_singleton_self _)
  by_cases hm : ∃ C ∈ comps K, (⟨e,y⟩ : Score.Position α) ∈ Score.incidences H C
  · obtain ⟨C,hC,hp⟩ := hm
    refine Or.inr ⟨C,hC,_,hp,?_⟩
    intro a ha hy
    have hlow := ha.degree hy
    have hsub : C ⊆ H.erase e := by
      intro u hu
      have hku := (isClosedIn_of_mem_comps hC).1 hu
      exact mem_erase.mpr ⟨fun h => hh (h ▸ hku), (mem_filter.mp (hk hku)).1⟩
    have h1 := E757.deg_mono hsub y
    have h2 := E757.deg_erase_add_one he hye
    change 2 ≤ deg C y at hlow
    omega
  exact Or.inl (missing_position_slack ha hk (mem_sdiff.mpr ⟨he,hh⟩) hye hne
    (fun C hc hp => hm ⟨C,hc,hp⟩))
end JSP621
