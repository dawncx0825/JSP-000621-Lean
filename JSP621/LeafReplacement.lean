module
public import JSP621.TwoCost
public import JSP621.WeakNumerics

/-!
The leaf substitution in Liu §5. Keep the actual arm points x,y and
choose t among the five other old interior points. These three labels
are fresh relative to the exterior, so no enlargement or relabeling of
the ground type is required.
-/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H G K : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {x y t : α} {i j : ℕ}

def swap (G : System α) (f l : Finset α) (x y t : α) : System α :=
  insert {t,x,y} (insert f (insert l G))

structure Data (G : System α) (f l : Finset α) (x y t : α) : Prop where
  xy : x ≠ y
  tx : t ≠ x
  ty : t ≠ y
  fresh : Disjoint (verts G) {t,x,y}
  first : f ∩ {t,x,y} = {x}
  second : l ∩ {t,x,y} = {y}
  miss : ∀ z ∈ f ∪ l, ¬ Available G z

theorem arm_unavailable (hcard : (contacts H k g).card = 2)
    (hd : tau (del H (inside g)) + 4 ≤ tau H)
    (hf : f ∈ externalEdges H k g) (hx : x ∈ f) :
    ¬ Available (del H (inside g)) x := by
  rintro ⟨U,hu,hxU⟩
  obtain ⟨T, ht, hT⟩ := three_after_erase hcard hf
  have h := restore_two hu.1 hT ⟨x,mem_inter.mpr ⟨hx,hxU⟩⟩
  have := hu.2
  omega

theorem of_arms (a : TwoArms H k g f l i j)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hcard : (contacts H k g).card = 2)
    (hd : tau (del H (inside g)) + 4 ≤ tau H) :
    ∃ t ∈ inside g, Data (del H (inside g)) f l (g i) (g j) t := by
  have hx : g i ∈ inside g := mem_image_of_mem _ a.pos
  have hy : g j ∈ inside g := mem_image_of_mem _ a.pos'
  have hxy : g i ≠ g j :=
    fun he => a.different (hg (mem_union_right _ a.pos) (mem_union_right _ a.pos') he)
  have hn : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr (show ¬ inside g ⊆ {g i,g j} from by
    intro h
    have := card_le_card h
    rw [card_pair hxy] at this
    omega)
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hs : ({t,g i,g j} : Finset α) ⊆ inside g :=
    insert_subset ht (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨t,ht,hxy,hn.1,hn.2,(disjoint_verts_del H _).mono_right hs,?_,?_,?_⟩
  · apply Subset.antisymm
    · exact (inter_subset_inter (Subset.refl _) hs).trans a.contact.subset
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨a.first,by simp⟩)
  · apply Subset.antisymm
    · exact (inter_subset_inter (Subset.refl _) hs).trans a.contact'.subset
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨a.flip.first,by simp⟩)
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact arm_unavailable hcard hd (f := f) (by rw [a.arms]; simp) hz
  exact arm_unavailable hcard hd (f := l) (by rw [a.arms]; simp) hz

theorem Data.xf (d : Data G f l x y t) : x ∈ f :=
  (mem_inter.mp (d.first.symm ▸ mem_singleton_self x : x ∈ f ∩ {t,x,y})).1

theorem Data.yl (d : Data G f l x y t) : y ∈ l :=
  (mem_inter.mp (d.second.symm ▸ mem_singleton_self y : y ∈ l ∩ {t,x,y})).1

theorem Data.edges_nonempty (d : Data G f l x y t) (hn : ∀ e ∈ G, e.Nonempty) :
    ∀ e ∈ swap G f l x y t, e.Nonempty := by
  intro e he
  simp only [swap,mem_insert] at he
  rcases he with rfl|rfl|rfl|he
  · exact insert_nonempty _ _
  · exact ⟨x,d.xf⟩
  · exact ⟨y,d.yl⟩
  exact hn _ he

theorem Data.tau_swap (d : Data G f l x y t) (hn : ∀ e ∈ G, e.Nonempty) :
    tau (swap G f l x y t) = tau G + 2 := by
  apply le_antisymm
  · obtain ⟨U,hu,-⟩ := exists_tauSet hn
    have cover : IsTransversal (swap G f l x y t) (insert x (insert y U)) := by
      intro e he
      simp only [swap,mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact ⟨x,by simp⟩
      · exact ⟨x,mem_inter.mpr ⟨d.xf,by simp⟩⟩
      · exact ⟨y,mem_inter.mpr ⟨d.yl,by simp⟩⟩
      exact isTransversal_mono ((subset_insert _ _).trans (subset_insert _ _)) hu.1 e he
    have := tau_le_card cover
    have := hu.2
    have := card_insert_le x (insert y U)
    have := card_insert_le y U
    omega
  obtain ⟨T,ht,-⟩ := exists_tauSet (d.edges_nonempty hn)
  let A : Finset α := {t,x,y}
  have hu : IsTransversal G (T \ A) := by
    intro e he
    obtain ⟨z,hz⟩ := ht.1 e (by simp [swap,he])
    obtain ⟨hze,hzt⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hze,mem_sdiff.mpr ⟨hzt,
      disjoint_left.mp d.fresh (mem_verts_of_mem he hze)⟩⟩⟩
  have hc := tau_le_card hu
  have hp := card_sdiff_add_card_inter T A
  have := ht.2
  have hh := (ht.1 A (mem_insert_self _ _)).card_pos
  rw [inter_comm] at hh
  by_contra! h
  have hm : IsTauSet G (T \ A) := ⟨hu,by omega⟩
  have hsub : ({x,y} : Finset α) ⊆ T ∩ A := by
    have bound : ∀ e ∈ ({f,l} : System α), ∀ z, e ∩ A = {z} → z ∈ T ∩ A := by
      intro e he z hz
      have he' : e ∈ swap G f l x y t := by
        simp only [mem_insert,mem_singleton] at he
        simp only [swap,mem_insert]
        tauto
      obtain ⟨v,hv⟩ := ht.1 e he'
      obtain ⟨hve,hvt⟩ := mem_inter.mp hv
      have hva : v ∈ A := by
        by_contra hnot
        apply d.miss v _ ⟨_,hm,mem_sdiff.mpr ⟨hvt,hnot⟩⟩
        rcases mem_insert.mp he with rfl|he
        · exact mem_union_left _ hve
        rw [mem_singleton.mp he] at hve
        exact mem_union_right _ hve
      have hvz : v = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hve,hva⟩)
      exact hvz ▸ mem_inter.mpr ⟨hvt,hva⟩
    exact insert_subset (bound f (by simp) x d.first)
      (singleton_subset_iff.mpr (bound l (by simp) y d.second))
  have hl := card_le_card hsub
  rw [card_pair d.xy] at hl
  omega

/-- Every equicost reduction retains both arms, even when the new
triple is itself redundant. -/
theorem Data.arms_essential (d : Data G f l x y t) (hn : ∀ e ∈ G, e.Nonempty)
    (hk : K ⊆ swap G f l x y t) (ht : tau K = tau (swap G f l x y t)) :
    f ∈ K ∧ l ∈ K := by
  obtain ⟨U,hu,-⟩ := exists_tauSet hn
  have no : ∀ z, IsTransversal K (insert z U) → False := by
    intro z h
    have := tau_le_card h
    have := card_insert_le z U
    have := d.tau_swap hn
    have := hu.2
    omega
  constructor
  · by_contra hf
    apply no y
    intro e he
    have hm := hk he
    simp only [swap,mem_insert] at hm
    rcases hm with rfl|rfl|rfl|hm
    · exact ⟨y,by simp⟩
    · contradiction
    · exact ⟨y,mem_inter.mpr ⟨d.yl,by simp⟩⟩
    exact isTransversal_mono (subset_insert _ _) hu.1 _ hm
  by_contra hl
  apply no x
  intro e he
  have hm := hk he
  simp only [swap,mem_insert] at hm
  rcases hm with rfl|rfl|rfl|hm
  · exact ⟨x,by simp⟩
  · exact ⟨x,mem_inter.mpr ⟨d.xf,by simp⟩⟩
  · contradiction
  exact isTransversal_mono (subset_insert _ _) hu.1 _ hm

theorem delete_base (a : TwoArms H k g f l i j) (hb : edges k g ⊆ H) :
    insert f (insert l (del H (inside g))) = H \ edges k g := by
  have h : ∀ e, e ∈ externalEdges H k g ↔ e = f ∨ e = l := by
    intro e
    rw [a.arms,mem_insert,mem_singleton]
  ext e
  rw [mem_insert,mem_insert,← or_assoc,← h]
  constructor
  · rintro (he|he)
    · exact (mem_filter.mp he).1
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun hm =>
      (mem_sdiff.mp (gone hb (Subset.refl _) hm)).2 he⟩
  intro he
  by_cases hd : Disjoint e (inside g)
  · exact Or.inr (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hd⟩)
  exact Or.inl (mem_filter.mpr ⟨he,hd⟩)

/-- The replacement loses at least four vertices and five edges. Equality
of support sizes is unnecessary, since lost isolates improve the value. -/
theorem comparison (a : TwoArms H k g f l i j)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (t : α) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    (verts M).card + 4 ≤ (verts H).card ∧ M.card + 5 ≤ H.card := by
  let A : Finset α := {t,g i,g j}
  let B := H \ edges k g
  have hs : insert f (insert l (del H (inside g))) = B := delete_base a hb
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have h6 : (edges k g).card = 6 := by
    unfold edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hsub : verts (insert A B) ⊆ (verts H \ inside g) ∪ A := by
    rw [verts_insert]
    refine union_subset subset_union_right ?_
    intro z hz
    by_cases hi : z ∈ inside g
    · obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
      rw [← hs,mem_insert,mem_insert] at he
      rcases he with he|he|he
      · rw [he] at hze
        have h : z ∈ f ∩ inside g := mem_inter.mpr ⟨hze,hi⟩
        rw [a.contact,mem_singleton] at h
        exact mem_union_right _ (by simp [A,h])
      · rw [he] at hze
        have h : z ∈ l ∩ inside g := mem_inter.mpr ⟨hze,hi⟩
        rw [a.contact',mem_singleton] at h
        exact mem_union_right _ (by simp [A,h])
      exact (disjoint_left.mp (mem_filter.mp he).2 hze hi).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨verts_mono sdiff_subset hz,hi⟩)
  have hv := (card_le_card hsub).trans (card_union_le _ _)
  have hv' := card_sdiff_add_card_eq_card (interior_support hb)
  have h3 : A.card ≤ 3 := by
    unfold A
    have := card_insert_le t {g i,g j}
    have := card_insert_le (g i) {g j}
    rw [card_singleton] at this
    omega
  have he : B.card + (edges k g).card = H.card := card_sdiff_add_card_eq_card hb
  have := card_insert_le A B
  dsimp only [swap]
  rw [hs]
  change (verts (insert A B)).card + 4 ≤ _ ∧ (insert A B).card + 5 ≤ _
  omega

theorem potential (a : TwoArms H k g f l i j)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hne : ∀ e ∈ H, e.Nonempty)
    (hd : tau H = tau (del H (inside g)) + 4)
    (d : Data (del H (inside g)) f l (g i) (g j) t) :
    value unitCost H ≤ value unitCost (swap (del H (inside g)) f l (g i) (g j) t) := by
  have := d.tau_swap (fun e he => hne e ((del_subset H _) he))
  obtain ⟨hv,hm⟩ := comparison a hg hb t
  rw [ordinary_value,ordinary_value]
  omega

end JSP621.Leaf
