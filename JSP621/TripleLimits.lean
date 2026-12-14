module
public import JSP621.TripleData

/-! Each surviving mark consumes incidence budget at every one of its
vertices. Ordinary components do not contain any such vertex, so this
same subtraction bounds the new links to any subcollection. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G L : System α} {s k d : ℕ}

theorem toll_limits (gh : G ⊆ H) (V : Finset α) (lv : verts L ⊆ V)
    (dv : ∀ p ∈ V, deg (L \ G) p ≤ deg (H \ G) p)
    (pos : (positions (H \ G) V).card ≤ 3 * k + s)
    (cnt : 3 * (L \ G).card ≤ (positions (L \ G) V).card + d)
    (le : (L \ G).card ≤ k) (h3 : ∀ e ∈ H, e.card = 3) :
    (∑ C ∈ comps L, toll H G L C) ≤
      s + 3 * (k - (L \ G).card) + d + 3 * (G \ L).card ∧
    ∀ B ⊆ comps L, (∀ C ∈ B, C ⊆ G) →
      (B.biUnion (links H)).card ≤ s + 3 * (k - (L \ G).card) + d +
        (B.biUnion (links G)).card := by
  let w := fun p => deg (H \ G) p - deg (L \ G) p
  have rem : ∑ p ∈ V, w p ≤ s + 3 * (k - (L \ G).card) + d := by
    have eq : (∑ p ∈ V, w p) + (positions (L \ G) V).card =
        (positions (H \ G) V).card := by
      rw [incidence_degree,incidence_degree,← sum_add_distrib]
      exact sum_congr rfl fun _ hp => Nat.sub_add_cancel (dv _ hp)
    omega
  constructor
  · have dis : (comps L : Set (System α)).PairwiseDisjoint verts :=
      fun _ hc _ hd => disjoint_verts_of_comps hc hd
    have sub : (comps L).biUnion verts ⊆ V := by
      intro x hx
      obtain ⟨C,hc,hx⟩ := mem_biUnion.mp hx
      exact lv (verts_mono (isClosedIn_of_mem_comps hc).1 hx)
    have bound := sum_le_sum_of_subset (f := fun x => w x + deg (G \ L) x) sub
    rw [sum_biUnion dis,sum_add_distrib,← incidence_degree] at bound
    have lim : (positions (G \ L) V).card ≤ 3 * (G \ L).card := by
      rw [positions,card_sigma]
      have sm : ∑ e ∈ G \ L, (e ∩ V).card ≤ ∑ _e ∈ G \ L, 3 :=
        sum_le_sum (fun _ he => (card_le_card inter_subset_left).trans
          (h3 _ (gh (mem_sdiff.mp he).1)).le)
      simpa [mul_comm] using sm
    exact bound.trans (Nat.add_le_add rem lim)
  intro B bs ordinary
  let U := V \ verts (L \ G)
  have cheap : (positions (H \ G) U).card ≤ ∑ p ∈ V, w p := by
    rw [incidence_degree]
    apply le_trans _ (sum_le_sum_of_subset (f := w) (show U ⊆ V from sdiff_subset))
    apply sum_le_sum
    intro p hp
    have no : deg (L \ G) p = 0 := by
      by_contra! bad
      exact (mem_sdiff.mp hp).2 (mem_verts_of_deg_pos (Nat.pos_of_ne_zero bad))
    simp [w,no]
  have sub : B.biUnion (links H) ⊆
      (positions (H \ G) U).image Sigma.fst ∪ B.biUnion (links G) := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨he,x,hx⟩ := mem_filter.mp ec
    obtain ⟨eh,nc⟩ := mem_sdiff.mp he
    by_cases eg : e ∈ G
    · exact mem_union_right _ (mem_biUnion.mpr ⟨C,hc,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨eg,nc⟩,x,hx⟩⟩)
    obtain ⟨xe,xc⟩ := mem_inter.mp hx
    have cl := isClosedIn_of_mem_comps (bs hc)
    have xu : x ∈ U := by
      refine mem_sdiff.mpr ⟨lv (verts_mono cl.1 xc),?_⟩
      intro bad
      obtain ⟨t,ht,xt⟩ := in_verts_iff.mp bad
      obtain ⟨tl,ng⟩ := mem_sdiff.mp ht
      exact ng (ordinary _ hc (cl.2 _ tl (not_disjoint_iff.mpr ⟨x,xt,xc⟩)))
    exact mem_union_left _ (mem_image.mpr ⟨⟨e,x⟩,
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eh,eg⟩,mem_inter.mpr ⟨xe,xu⟩⟩,rfl⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_image_le.trans (cheap.trans rem)) _)

end JSP621.Score
