module
public import JSP621.RawHall
public import JSP621.RawArms

/-!
In a failed simultaneous prescription each enabling end is incompatible
with all off-points of the opposite arm. A side packing can spend at most
one slot beyond the old links it touches.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {G H K O C : System α} {P : Finset (System α)}
  {a b : Occ α} {f j : Finset α} {u v x y p q : α}

theorem raw_side_sub (hk : K ⊆ replaceTwo H a b f j)
    (hc : C ∈ comps K) (hf : f ∉ C) (hj : j ∉ C) : C ⊆ exterior H a b := by
  intro e he
  have hm := hk ((isClosedIn_of_mem_comps hc).1 he)
  exact (mem_insert.mp ((mem_insert.mp hm).resolve_left (fun h => hf (h ▸ he)))).resolve_left
    (fun h => hj (h ▸ he))

private theorem force_end (ha : Valid O H a) (hp : p ∈ verts a.1 \ a.2)
    (hd : Disjoint (verts G) a.2) {e T : Finset α} (he : e ∈ a.1) (hpe : p ∈ e)
    (ht : IsTauSet G T) (hm : (e ∩ T).Nonempty) : p ∈ T := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨hze,hzt⟩ := mem_inter.mp hz
  have hv := available_mem (G := G) (z := z) ⟨T,ht,hzt⟩
  have hl := ha.two_inside he
  obtain ⟨_,_,k,g,hg,eq,_⟩ := ha
  rw [eq] at he
  obtain ⟨d,hd',rfl⟩ := mem_image.mp he
  have hcard : (d.image g).card ≤ 3 := card_image_le.trans ((incidence k).2.2.1 d hd').1.le
  have := card_sdiff_add_card_inter (d.image g) a.2
  have sub : (d.image g \ a.2).card ≤ 1 := by omega
  have eq' := card_le_one.mp sub _ (mem_sdiff.mpr ⟨hpe,(mem_sdiff.mp hp).2⟩)
    _ (mem_sdiff.mpr ⟨hze,disjoint_left.mp hd hv⟩)
  exact eq'.symm ▸ hzt

private theorem keep_off (hp : P ⊆ comps K) (hg : ∀ C ∈ P, C ⊆ G)
    (hj : j ∈ K) (nj : ∀ C ∈ P, j ∉ C) (hj3 : j.card = 3)
    (av : ∀ w ∈ armEdge j v q, Available G w)
    {U : System α → Finset α} (hu : ∀ C ∈ P, IsTauSet C (U C))
    (hcov : IsTransversal (P.biUnion (links G)) (P.biUnion U)) :
    ∃ T, IsTauSet G T ∧ P.biUnion U ⊆ T ∧ (armEdge j v q ∩ T).Nonempty := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (j.erase v).card by
    have := card_le_card (show j ⊆ insert v (j.erase v) by
      intro z hz; by_cases h : z = v <;> simp [h,hz])
    have := card_insert_le v (j.erase v)
    omega)
  obtain ⟨T,ht,hwT⟩ := av w (mem_insert_of_mem hw)
  obtain ⟨R,hr,sub,hwr⟩ := swap_keep hp hg hu hcov ht hwT (fun C hc hv =>
    nj C hc ((isClosedIn_of_mem_comps (hp hc)).2 _ hj
      (not_disjoint_iff.mpr ⟨w,mem_of_mem_erase hw,hv⟩)))
  exact ⟨R,hr,sub,w,mem_inter.mpr ⟨mem_insert_of_mem hw,hwr⟩⟩

theorem raw_slots (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (h3 : ∀ e ∈ H, e.card = 3) (hc : Connected H) (hn : ∀ e ∈ H, e.Nonempty)
    (cr : Critical H) (hk : K ⊆ replaceTwo H a b f j) (ha : f ∈ K) (hb : j ∈ K)
    (hp : P ⊆ comps K) (hs : ∀ C ∈ P, f ∉ C ∧ j ∉ C)
    (c : System α → ℕ) (cap : ∀ C ∈ P, Slots H C (c C)) :
    (∑ C ∈ P, c C) ≤ (P.biUnion (links (exterior H a b))).card + 1 := by
  let G := exterior H a b
  have gh : G ⊆ H := del_subset _ _
  have dg : Disjoint (verts G) (a.2 ∪ b.2) := disjoint_verts_del _ _
  have side : ∀ C ∈ P, C ⊆ G := fun C hC => raw_side_sub hk (hp hC) (hs C hC).1 (hs C hC).2
  by_contra! bad
  obtain ⟨X,hx,large,fits⟩ := spare_hall c gh (fun C hC => (cap C hC).capacity) bad
  have nx : X.Nonempty := by
    by_contra! empty
    simp [empty] at large
  have st := strict_matching hc hn cr X c nx
    (fun C hC => ⟨nonempty_of_mem_comps (hp (hx hC)),(side C (hx hC)).trans gh,
      fun rev => (hs C (hx hC)).1 (rev (mem_sdiff.mp r.outsideA).1)⟩)
    (fun _ hC _ hD ne => disjoint_verts_of_comps (hp (hx hC)) (hp (hx hD)) ne)
    (fun C hC => (cap C (hx hC)).capacity)
  let A := positions a.1 ((verts G).erase p)
  let B := positions b.1 ((verts G).erase q)
  have bound : (A ∪ B).card ≤ 2 := (card_union_le A B).trans
    (Nat.add_le_add (s.first.valid.away_erase r.endA (dg.mono_right subset_union_left))
      (s.second.valid.away_erase r.endB (dg.mono_right subset_union_right)))
  have pool : X.biUnion (links H) ⊆ X.biUnion (links G) ∪ (A ∪ B).image Sigma.fst := by
    intro e he
    obtain ⟨C,hC,hmem⟩ := mem_biUnion.mp he
    obtain ⟨hem,z,hz⟩ := mem_filter.mp hmem
    obtain ⟨hze,hzC⟩ := mem_inter.mp hz
    have hv := verts_mono (side C (hx hC)) hzC
    by_cases hG : e ∈ G
    · exact mem_union_left _ (mem_biUnion.mpr ⟨C,hC,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hG,(mem_sdiff.mp hem).2⟩,z,hz⟩⟩)
    have hrem : e ∈ H \ exterior H a b := mem_sdiff.mpr ⟨(mem_sdiff.mp hem).1,hG⟩
    rw [r.removed,mem_union,mem_union,mem_insert,mem_singleton] at hrem
    have ne : e ∉ K := (mem_sdiff.mp (surviving_links H K
      (mem_biUnion.mpr ⟨C,hp (hx hC),hmem⟩))).2
    obtain ⟨U,hu,hcov⟩ := fits e he
    have ht : IsTransversal (X.biUnion (links G)) (X.biUnion U) :=
      fun _ hh => hcov _ (mem_insert_of_mem hh)
    refine mem_union_right _ (mem_image.mpr ⟨⟨e,z⟩,?_,rfl⟩)
    rcases hrem with (h|h)|(rfl|rfl)
    · refine mem_union_left _ (mem_sigma.mpr ⟨h,mem_inter.mpr ⟨hze,mem_erase.mpr ⟨?_,hv⟩⟩⟩)
      rintro rfl
      obtain ⟨T,hT,sub,meets⟩ := keep_off (hx.trans hp) (fun C h => side C (hx h)) hb
        (fun C h => (hs C (hx h)).2) (h3 _ (mem_sdiff.mp r.outsideB).1) r.availableB hu ht
      have hz' := force_end s.first.valid r.endA (dg.mono_right subset_union_left) h hze hT
        (isTransversal_mono sub hcov e (mem_insert_self _ _))
      exact not_disjoint_iff_nonempty_inter.mpr meets
        (r.un T hT ⟨_,mem_inter.mpr ⟨mem_insert_self _ _,hz'⟩⟩)
    · refine mem_union_right _ (mem_sigma.mpr ⟨h,mem_inter.mpr ⟨hze,mem_erase.mpr ⟨?_,hv⟩⟩⟩)
      rintro rfl
      obtain ⟨T,hT,sub,meets⟩ := keep_off (hx.trans hp) (fun C h => side C (hx h)) ha
        (fun C h => (hs C (hx h)).1) (h3 _ (mem_sdiff.mp r.outsideA).1) r.availableA hu ht
      have hz' := force_end s.second.valid r.endB (dg.mono_right subset_union_right) h hze hT
        (isTransversal_mono sub hcov e (mem_insert_self _ _))
      exact disjoint_left.mp (r.un T hT meets) (mem_insert_self _ _) hz'
    · exact (ne ha).elim
    exact (ne hb).elim
  have := (card_le_card pool).trans (card_union_le _ _)
  have := (card_image_le (f := Sigma.fst) (s := A ∪ B)).trans bound
  change (X.biUnion (links G)).card + 2 ≤ _ at large
  omega
end JSP621.Score
