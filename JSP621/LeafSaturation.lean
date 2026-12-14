module
public import JSP621.LeafPresent

/-!
Reserve the enabling end in the leaf substitution, Liu §5. Hall is
applied directly to the removed old edges and the enabling end edge.
Replacing the side parts of a fixed exterior minimum avoids a separate
additivity argument for the special component.
-/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H G K C S : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ} {P : Finset (System α)}

/-- Match any specified subset of the ambient link pool if that pool
exceeds total capacity by at most one and the subset fits the capacity. -/
theorem match_pool (c : System α → ℕ) {D A : System α}
    (hs : ∀ X ⊆ P, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links H)).card)
    (hl : P.biUnion (links H) ⊆ A) (hd : D ⊆ A)
    (ha : A.card ≤ (∑ C ∈ P, c C) + 1) (hc : D.card ≤ ∑ C ∈ P, c C)
    (cap : ∀ C ∈ P, HasCapacity H C (c C)) :
    ∃ U : System α → Finset α, (∀ C ∈ P, IsTauSet C (U C)) ∧
      IsTransversal D (P.biUnion U) := by
  let N := fun e => P.filter fun C => e ∈ links H C
  have hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion N, c C := by
    intro W hw
    have hsub : W.biUnion N ⊆ P := by
      intro C hC
      obtain ⟨e,_,h⟩ := mem_biUnion.mp hC
      exact (mem_filter.mp h).1
    have hcomp : (P \ W.biUnion N).biUnion (links H) ⊆ A \ W := by
      intro e he
      obtain ⟨C,hC,hm⟩ := mem_biUnion.mp he
      obtain ⟨hC,hn⟩ := mem_sdiff.mp hC
      exact mem_sdiff.mpr ⟨hl (mem_biUnion.mpr ⟨C,hC,hm⟩),fun h =>
        hn (mem_biUnion.mpr ⟨e,h,mem_filter.mpr ⟨hC,hm⟩⟩)⟩
    have he := sum_sdiff (f := c) hsub
    rcases (P \ W.biUnion N).eq_empty_or_nonempty with hem|hne
    · rw [hem,sum_empty] at he
      have := card_le_card hw
      omega
    have hlt := (hs _ sdiff_subset hne).trans_le (card_le_card hcomp)
    have := card_sdiff_add_card_eq_card (hw.trans hd)
    omega
  obtain ⟨a,bound,mem,cover,_⟩ := hall_capacity _ _ hall
  have can : ∀ C ∈ P, ∃ U, IsTauSet C U ∧ IsTransversal (a C) U :=
    fun C hC => cap C hC (a C) (fun e he => (mem_filter.mp (mem C e he).2).2) (bound C)
  choose! U hU using can
  refine ⟨U,fun C hC => (hU C hC).1,?_⟩
  intro e he
  obtain ⟨C,hC,ha⟩ := cover e he
  have hcp := (mem_filter.mp hC).1
  obtain ⟨x,hx⟩ := (hU C hcp).2 e ha
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,
    mem_biUnion.mpr ⟨C,hcp,(mem_inter.mp hx).2⟩⟩⟩

/-- Substitute minima on the sides of a disjoint decomposition into
an exterior minimum, preserving its size when all affected links are hit. -/
theorem replace_sides (hne : ∀ e ∈ G, e.Nonempty)
    (hp : P ⊆ comps K) (hg : ∀ C ∈ P, C ⊆ G)
    {U : System α → Finset α} (hu : ∀ C ∈ P, IsTauSet C (U C))
    (hcover : IsTransversal (G \ K) (P.biUnion U)) :
    ∃ T, IsTauSet G T ∧ P.biUnion U ⊆ T := by
  obtain ⟨T,ht,_⟩ := exists_tauSet hne
  let V := fun C => T ∩ verts C
  have localSize : ∀ C ∈ P, (U C).card ≤ (V C).card := by
    intro C hC
    rw [(hu C hC).2]
    apply tau_le_card
    intro e he
    obtain ⟨z,hz⟩ := ht.1 e (hg C hC he)
    obtain ⟨he',hz'⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨he',mem_inter.mpr ⟨hz',mem_verts_of_mem he he'⟩⟩⟩
  have dis : (P : Set (System α)).PairwiseDisjoint V :=
    fun _ hC _ hD hcd => (disjoint_verts_of_comps (hp hC) (hp hD) hcd).mono
      inter_subset_right inter_subset_right
  have sz : (P.biUnion U).card ≤ (P.biUnion V).card := by
    rw [card_biUnion dis]
    exact card_biUnion_le.trans (sum_le_sum localSize)
  have sub : P.biUnion V ⊆ T := by
    intro z hz
    obtain ⟨C,_,h⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp h).1
  have tr : IsTransversal G ((T \ P.biUnion V) ∪ P.biUnion U) := by
    intro e he
    by_cases hk : e ∈ K
    · obtain ⟨x,hx⟩ := ht.1 e he
      obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
      by_cases hxv : x ∈ P.biUnion V
      · obtain ⟨C,hC,hxv⟩ := mem_biUnion.mp hxv
        have hm := (isClosedIn_of_mem_comps (hp hC)).2 e hk
          (not_disjoint_iff.mpr ⟨x,hxe,(mem_inter.mp hxv).2⟩)
        obtain ⟨z,hz⟩ := (hu C hC).1 e hm
        exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_right _
          (mem_biUnion.mpr ⟨C,hC,(mem_inter.mp hz).2⟩)⟩⟩
      exact ⟨x,mem_inter.mpr ⟨hxe,mem_union_left _ (mem_sdiff.mpr ⟨hxt,hxv⟩)⟩⟩
    exact isTransversal_mono subset_union_right hcover e (mem_sdiff.mpr ⟨he,hk⟩)
  refine ⟨_,⟨tr,le_antisymm ?_ (tau_le_card tr)⟩,subset_union_right⟩
  apply (card_union_le _ _).trans
  have := card_sdiff_add_card_eq_card sub
  have := ht.2
  omega

/-- Some end edge cannot be hit by any minimum of the exterior. -/
theorem inaccessible_edge (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior))
    (hd : tau (del H (inside g)) + 4 ≤ tau H) :
    ∃ e ∈ (positions (edges k g) (verts H \ inside g)).image Sigma.fst,
      ∀ T, IsTauSet (del H (inside g)) T → ¬ (e ∩ T).Nonempty := by
  obtain ⟨z,hz,_,hen,_⟩ := ar.enabled
  have hu := ar.enabling_unavailable hd hen
  have hmem : z ∈ (base k).biUnion id := by
    rw [(incidence k).2.1]
    exact mem_union_left _ hz
  obtain ⟨e,he,hze⟩ := mem_biUnion.mp hmem
  have hgz := end_support hb hg (mem_image_of_mem _ hz)
  refine ⟨e.image g,mem_image.mpr ⟨⟨e.image g,g z⟩,mem_sigma.mpr
    ⟨mem_image_of_mem _ he,mem_inter.mpr ⟨mem_image_of_mem _ hze,hgz⟩⟩,rfl⟩,?_⟩
  rintro T ht ⟨x,hx⟩
  obtain ⟨hxe,hxt⟩ := mem_inter.mp hx
  have hxi : x ∉ inside g := by
    intro h
    have htr : IsTransversal (del H (inside g)) (T.erase x) := by
      intro b hb
      obtain ⟨y,hy⟩ := ht.1 b hb
      obtain ⟨hyb,hyt⟩ := mem_inter.mp hy
      exact ⟨y,mem_inter.mpr ⟨hyb,mem_erase.mpr ⟨fun h' =>
        disjoint_left.mp (mem_filter.mp hb).2 hyb (h'.symm ▸ h),hyt⟩⟩⟩
    have := tau_le_card htr
    have := ht.2
    have := card_erase_lt_of_mem hxt
    omega
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hxe
  obtain ⟨he3,hi2⟩ := (incidence k).2.2.1 e he
  have hc : (e \ interior).card ≤ 1 := by
    have := card_sdiff_add_card_inter e interior
    omega
  have heq := card_le_one.mp hc u (mem_sdiff.mpr ⟨hu',fun h => hxi (mem_image_of_mem _ h)⟩)
    z (mem_sdiff.mpr ⟨hze,fun h => (mem_sdiff.mp hgz).2 (mem_image_of_mem _ h)⟩)
  exact hu ⟨T,ht,heq ▸ hxt⟩

/-- The sides of any reduction use at most j slots. Saturation at j+1
would match the enabling end edge along with all j old removals. -/
theorem reserve_end (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hc : Connected H)
    (hne : ∀ e ∈ H, e.Nonempty) (cr : Critical H)
    (hd : tau (del H (inside g)) + 4 ≤ tau H)
    (hp : P ⊆ comps K) (hside : ∀ C ∈ P, C ⊆ del H (inside g))
    (c : System α → ℕ) (cap : ∀ C ∈ P, HasCapacity H C (c C)) :
    (∑ C ∈ P, c C) ≤ ((H \ edges k g) \ K).card := by
  by_contra! h
  let J := (H \ edges k g) \ K
  let B := (positions (edges k g) (verts H \ inside g)).image Sigma.fst
  have hB : B.card ≤ 2 := card_image_le.trans (base_budget H k hg)
  obtain ⟨e,he,hbad⟩ := inaccessible_edge ar hb hg hd
  have hproper : ∀ C ∈ P, C ⊂ H := fun C hC => lt_of_le_of_lt (hside C hC)
    (del_ssubset (interior_support hb) ⟨g i,mem_image_of_mem _ ar.pos⟩)
  have hs : ∀ X ⊆ P, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links H)).card := by
    intro X hx hnx
    exact strict_matching hc hne cr X c hnx
      (fun C hC => ⟨nonempty_of_mem_comps (hp (hx hC)),hproper C (hx hC)⟩)
      (fun _ hC _ hD hn => disjoint_verts_of_comps (hp (hx hC)) (hp (hx hD)) hn)
      (fun C hC => cap C (hx hC))
  have hl : P.biUnion (links H) ⊆ J ∪ B := by
    intro a ha
    obtain ⟨C,hC,hm⟩ := mem_biUnion.mp ha
    have hn := surviving_links H K (mem_biUnion.mpr ⟨C,hp hC,hm⟩)
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hn
    by_cases hh : a ∈ edges k g
    · obtain ⟨_,x,hx⟩ := mem_filter.mp hm
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      have hv := mem_sdiff.mpr ⟨verts_mono (hproper C hC).1 hy,
        disjoint_left.mp (disjoint_verts_del H _) (verts_mono (hside C hC) hy)⟩
      exact mem_union_right _ (mem_image.mpr ⟨⟨a,x⟩,
        mem_sigma.mpr ⟨hh,mem_inter.mpr ⟨hx,hv⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hh⟩,hn⟩)
  change J.card < ∑ C ∈ P, c C at h
  obtain ⟨U,hu,hcov⟩ := match_pool c hs hl (insert_subset (mem_union_right J he) subset_union_left)
    ((card_union_le J B).trans (by omega)) ((card_insert_le e J).trans h) cap
  have htr : IsTransversal (del H (inside g) \ K) (P.biUnion U) := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    have ha' : a ∈ H \ edges k g := by
      rw [← delete_base ar hb]
      exact mem_insert_of_mem (mem_insert_of_mem ha)
    exact hcov a (mem_insert_of_mem (mem_sdiff.mpr ⟨ha',hn⟩))
  obtain ⟨T,ht,ht'⟩ := replace_sides (fun a ha => hne a ((del_subset H _) ha)) hp hside hu htr
  exact hbad T ht (isTransversal_mono ht' hcov e (mem_insert_self _ _))

theorem side_subset (ar : TwoArms H k g f l i j)
    (hk : K ⊆ swap (del H (inside g)) f l (g i) (g j) t)
    (hs : S ∈ comps K) (ht : {t,g i,g j} ∈ S)
    (hC : C ∈ (comps K).erase S) : C ⊆ del H (inside g) := by
  obtain ⟨hne,hC⟩ := mem_erase.mp hC
  have hdis := disjoint_verts_of_comps hC hs hne
  intro e he
  have hm := hk ((isClosedIn_of_mem_comps hC).1 he)
  simp only [swap,mem_insert] at hm
  rcases hm with h|h|h|h
  · rw [h] at he
    exact (disjoint_left.mp hdis (mem_verts_of_mem he (mem_insert_self _ _))
      (mem_verts_of_mem ht (by simp))).elim
  · rw [h] at he
    exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.first)
      (mem_verts_of_mem ht (by simp))).elim
  · rw [h] at he
    exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.flip.first)
      (mem_verts_of_mem ht (by simp))).elim
  exact h

end JSP621.Leaf
