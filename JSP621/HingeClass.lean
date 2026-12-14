module
public import JSP621.HingePattern

/-! The four-edge substitution preserves the ordinary class. If all
four new edges occur, their old support contains the replaced edge.
Otherwise the fresh points already pay for all new edges. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α} {G : System α}

private def W : Finset (Fin 7) := {0,1,2}
set_option maxRecDepth 8192 in
private theorem grid_count : ∀ J ∈ grid.powerset, 0 < J.card →
    J.card + 2 ≤ (verts J).card ∧ (J.card ≤ (verts J ∩ W).card ∨ J = grid) := by
  have empty : grid.powerset.filter (fun J => 0 < J.card ∧
      (J.card + 2 > (verts J).card ∨ (J.card > (verts J ∩ W).card ∧ J ≠ grid))) = ∅ := by
    decide +kernel
  intro J hJ ne
  by_contra! bad
  have hbad : J.card + 2 > (verts J).card ∨ (J.card > (verts J ∩ W).card ∧ J ≠ grid) := by
    by_cases h : J.card + 2 > (verts J).card
    · exact Or.inl h
    exact Or.inr (bad (by omega))
  have h := (show J ∈ grid.powerset.filter (fun K => 0 < K.card ∧
      (K.card + 2 > (verts K).card ∨ (K.card > (verts K ∩ W).card ∧ K ≠ grid))) from
    mem_filter.mpr ⟨hJ,ne,hbad⟩)
  rw [empty] at h
  exact notMem_empty _ h

private theorem grid_sparse (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (fresh : E g ∉ G) (hc : ClassQ (insert (E g) G)) : Sparse (swap g G) := by
  intro S hs
  let J := grid.filter (fun e => e.image g ⊆ S)
  let K := G.filter (· ⊆ S)
  have sk : K ⊆ G := filter_subset _ _
  have cnt : ((swap g G).filter (· ⊆ S)).card ≤ J.card + K.card := by
    have sub : (swap g G).filter (· ⊆ S) ⊆ J.image (Finset.image g) ∪ K := by
      intro e he
      obtain ⟨he,hS⟩ := mem_filter.mp he
      rcases mem_union.mp he with he|he
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hS⟩,rfl⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨he,hS⟩)
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right card_image_le _)
  have cg := hc.sub (subset_insert _ _)
  rcases J.eq_empty_or_nonempty with e|ne
  · have c : K.card + 2 ≤ S.card := cg.2.1 S hs
    rw [e,card_empty] at cnt;omega
  obtain ⟨m,n⟩ := grid_count J (mem_powerset.mpr (filter_subset _ _)) ne.card_pos
  have sv : (verts J).image g ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact (mem_filter.mp he).2 (mem_image_of_mem _ xe)
  rcases K.eq_empty_or_nonempty with e|nk
  · have := card_le_card sv
    rw [card_image_of_injective _ hg] at this
    rw [e,card_empty] at cnt
    omega
  have ks : verts K ⊆ S := by
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact (mem_filter.mp he).2 xe
  rcases n with n|n
  · have dd : Disjoint ((verts J ∩ W).image g) (verts K) :=
      hd.mono (image_mono g inter_subset_right) (verts_mono sk)
    have sub : (verts J ∩ W).image g ∪ verts K ⊆ S :=
      union_subset ((image_mono g inter_subset_left).trans sv) ks
    have c := card_le_card sub
    rw [card_union_of_disjoint dd,card_image_of_injective _ hg] at c
    have := sparse_count (cg.1.mono sk) (sparse_subset cg.2.1 sk) nk
    omega
  rw [n] at sv cnt
  have sub : row g ∪ verts (insert (E g) K) ⊆ S := by
    rw [verts_insert]
    exact union_subset ((image_mono _ (by decide)).trans sv)
      (union_subset ((image_mono _ (by decide)).trans sv) ks)
  have dd : Disjoint (row g) (verts (insert (E g) K)) := by
    rw [verts_insert,disjoint_union_right]
    exact ⟨(disjoint hg).mono_right subset_union_right,hd.mono_right (verts_mono sk)⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint dd,cardRow hg] at c
  have cs := hc.sub (insert_subset_insert (E g) sk)
  have bound := sparse_count cs.1 cs.2.1 (insert_nonempty _ _)
  rw [card_insert_of_notMem (fun h => fresh (sk h))] at bound
  have grid4 : grid.card = 4 := by decide
  omega

private theorem union_linear (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (fresh : E g ∉ G) (hc : ClassQ (insert (E g) G))
    (nb : ∀ e ∈ G, g 4 ∈ e → g 5 ∉ e) : IsL3 (swap g G) := by
  have cg := hc.sub (subset_insert _ _)
  have mixed : ∀ e ∈ R g, ∀ f ∈ G, (e ∩ f).card ≤ 1 := by
    intro e he f hf
    have old := hc.1.1.linear _ (mem_insert_self _ _) f (mem_insert_of_mem hf)
      (fun eq => fresh (eq ▸ hf))
    have miss : ∀ x ∈ row g, x ∉ f := fun _ hx xf =>
      disjoint_left.mp hd hx (mem_verts_of_mem hf xf)
    have nx := miss (g 0) (by simp [row])
    have ny := miss (g 1) (by simp [row])
    have nz := miss (g 2) (by simp [row])
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr miss),card_empty]
      decide
    · refine (card_le_card ?_).trans old
      intro z hz
      simp only [E,image_insert,image_singleton,mem_inter,mem_insert,mem_singleton] at hz ⊢
      grind
    · apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      have := nb f hf
      grind
    refine (card_le_card ?_).trans old
    intro z hz
    simp only [E,image_insert,image_singleton,mem_inter,mem_insert,mem_singleton] at hz ⊢
    grind
  constructor
  · exact fun e he => (mem_union.mp he).elim ((linear hg).card3 _) (cg.1.1.card3 _)
  intro e he f hf ne
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
  · exact (linear hg).linear _ he _ hf ne
  · exact mixed _ he _ hf
  · rw [inter_comm];exact mixed _ hf _ he
  exact cg.1.1.linear _ he _ hf ne

theorem closed (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (fresh : E g ∉ G) (hc : ClassQ (insert (E g) G))
    (nb : ∀ e ∈ G, g 4 ∈ e → g 5 ∉ e) : ClassQ (swap g G) := by
  have free : F7Free (swap g G) ∧ QFree (swap g G) := by
    by_contra no
    obtain ⟨D,s,c⟩ := copy_of_bad no
    apply c.not_class _ hc
    intro e he
    rcases mem_union.mp (s he) with he'|he'
    · obtain ⟨x,hx⟩ := touches he'
      have := row_low hg hd s (copy_pattern c) x (mem_inter.mp hx).2
      have := c.low x (mem_verts_of_mem he (mem_inter.mp hx).1)
      omega
    exact mem_insert_of_mem he'
  exact ⟨⟨union_linear hg hd fresh hc nb,free.1⟩,grid_sparse hg hd fresh hc,free.2⟩

end JSP621.Hinge
