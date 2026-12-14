module
public import JSP621.ColumnShape

/-! Either of the two arms at the merged vertex can be marked.
The proof also permits ordinary constraints on the clean column when
the exterior rank of the three remaining pairs is at least three. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Block Obstruction FiveFrame Five
variable {α : Type*} [DecidableEq α] {N A H W J : System α} {g : ℕ → α}
  {i j : ℕ} {e f : Finset α} {x : α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g

variable (d : CleanColumn N A g)
include d

theorem away (hi : i ∈ ({0,1,2,3} : Finset ℕ)) : Disjoint (ends N A g) (P i) := by
  have ir := (show ({0,1,2,3} : Finset ℕ) ⊆ rim by decide) hi
  have ne := (show ∀ i ∈ ({0,1,2,3} : Finset ℕ), 4 ≠ i ∧ 5 ≠ i by decide) i hi
  exact disjoint_union_left.mpr ⟨d.apart _ (by decide) _ ir ne.1,d.apart _ (by decide) _ ir ne.2⟩

theorem top_away : Disjoint V (ends N A g) :=
  (exterior_disjoint N A).mono d.top_sub d.ends_sub

theorem free_nonbase (h : FiveHost H N A) (he : e ∈ G) (ne : e ∉ B) :
    Disjoint e (ends N A g) := by
  rcases mem_insert.mp he with rfl|he
  · exact d.top_away
  have arm (i j : ℕ) (ir : i ∈ ({0,1,2,3} : Finset ℕ)) (jv : g j ∈ V) :
      Disjoint (insert (g j) (P i)) (ends N A g) :=
    disjoint_insert_left.mpr ⟨disjoint_left.mp d.top_away jv,(d.away ir).symm⟩
  rcases d.trim_cases h he with eb|rfl|rfl|rfl|rfl
  · exact (ne eb).elim
  · exact arm 0 0 (by decide) (by simp [top])
  · exact arm 3 0 (by decide) (by simp [top])
  · exact arm 1 1 (by decide) (by simp [top])
  exact arm 2 2 (by decide) (by simp [top])

theorem linear_plus (h : FiveHost H N A) (cl : ClassQ (W ∪ B))
    (ws : verts W ⊆ ends N A g) : IsL3 (W ∪ G) := by
  have lin := d.linear h
  have li := cl.1.1
  have cross : ∀ e ∈ W, ∀ f ∈ G, e ≠ f → (e ∩ f).card ≤ 1 := by
    intro e he f hf ne
    by_cases fb : f ∈ B
    · exact li.linear _ (mem_union_left _ he) _ (mem_union_right _ fb) ne
    have dis := (d.free_nonbase h hf fb).symm.mono_left (fun _ hx => ws (mem_verts_of_mem he hx))
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty];decide
  constructor
  · intro e he
    exact (mem_union.mp he).elim (fun h => li.card3 _ (mem_union_left _ h)) (lin.card3 e)
  intro e he f hf ne
  rcases mem_union.mp he with ew|eg <;> rcases mem_union.mp hf with fw|fg
  · exact li.linear _ (mem_union_left _ ew) _ (mem_union_left _ fw) ne
  · exact cross _ ew _ fg ne
  · rw [inter_comm];exact cross _ fw _ eg ne.symm
  exact lin.linear e eg f fg ne

theorem through_z (h : FiveHost H N A) (he : e ∈ T) (ze : g 0 ∈ e) :
    e = D 0 ∨ e = D 3 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  rcases model_original ze with zu|zu
  · exact Or.inl ((d.diagram h).single_z hu (d.sing _ (by decide)) zu (Or.inl rfl))
  exact Or.inr ((d.diagram h).single_z hu (d.sing _ (by decide)) zu (Or.inr rfl))

theorem one_z (h : FiveHost H N A) (hi : i ∈ ({0,3} : Finset ℕ))
    (hj : j ∈ ({0,3} : Finset ℕ)) (ne : j ≠ i) (he : e ∈ (T).erase (D i)) (ze : g 0 ∈ e) :
    e = D j := by
  obtain ⟨no,he⟩ := mem_erase.mp he
  have hz := d.through_z h he ze
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (ne rfl).elim
  · exact hz.resolve_left no
  · exact hz.resolve_right no
  exact (ne rfl).elim

private theorem count_aux (h : FiveHost H N A) (hi : i ∈ ({0,3} : Finset ℕ))
    (ws : verts W ⊆ ends N A g)
    (rk : 3 ≤ Exterior.rank (W ∪ B) (P 1 ∪ P 2 ∪ P j))
    (hj : j ∈ ({0,3} : Finset ℕ)) (ne : j ≠ i)
    (sub : J ⊆ W ∪ (T).erase (D i)) (vj : V ⊆ verts J) : J.card + 3 ≤ (verts J).card := by
  let X := W ∪ B
  have away : ∀ e ∈ X, Disjoint e V := by
    intro e he
    rcases mem_union.mp he with ew|eb
    · exact d.top_away.symm.mono_left (fun _ hx => ws (mem_verts_of_mem ew hx))
    exact (d.diagram h).exterior_cut eb
  have port : ∀ x ∈ V, ∃ e ∈ J, e ∈ (T).erase (D i) ∧ x ∈ e := by
    intro x xv
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp (vj xv)
    exact ⟨e,he,(mem_union.mp (sub he)).resolve_left (fun ew =>
      disjoint_left.mp (away _ (mem_union_left _ ew)) xe xv),xe⟩
  have both (k : ℕ) (hk : k ∈ ({1,2} : Finset ℕ)) : P k ⊆ verts J := by
    have kv : g k ∈ V := mem_insert_of_mem (by simpa using mem_image_of_mem g hk)
    obtain ⟨e,he,et,ke⟩ := port _ kv
    rw [(d.diagram h).port_unique hk (mem_filter.mp (mem_erase.mp et).2).1 ke] at he
    exact fun _ hx => mem_verts_of_mem he (mem_insert_of_mem hx)
  have z : P j ⊆ verts J := by
    obtain ⟨e,he,et,ze⟩ := port _ (mem_insert_self _ _)
    rw [d.one_z h hi hj ne et ze] at he
    exact fun _ hx => mem_verts_of_mem he (mem_insert_of_mem hx)
  have low : Exterior.support (J ∩ X) ∪ (P 1 ∪ P 2 ∪ P j) ⊆ verts J \ V := by
    intro x hm
    rcases mem_union.mp hm with m|m
    · obtain ⟨e,he,xe⟩ := in_verts_iff.mp m
      obtain ⟨ej,ex⟩ := mem_inter.mp he
      exact mem_sdiff.mpr ⟨mem_verts_of_mem ej xe,disjoint_left.mp (away _ ex) xe⟩
    have n : x ∉ verts A := by
      rcases mem_union.mp m with l|r
      · rcases mem_union.mp l with l|r
        · exact (mem_sdiff.mp l).2
        exact (mem_sdiff.mp r).2
      exact (mem_sdiff.mp r).2
    exact mem_sdiff.mpr ⟨union_subset (union_subset (both 1 (by decide)) (both 2 (by decide))) z m,
      fun h => n (d.top_sub h)⟩
  have ub : J \ X ⊆ {D j,insert (g 1) (P 1),insert (g 2) (P 2)} := by
    intro e he
    obtain ⟨ej,en⟩ := mem_sdiff.mp he
    have et := (mem_union.mp (sub ej)).resolve_left (fun ew => en (mem_union_left _ ew))
    have em := (mem_erase.mp et).2
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp (fun q =>
      en (mem_union_right _ ((d.diagram h).off em q)))
    simp only [top,mem_insert,mem_singleton] at xv
    simp only [mem_insert,mem_singleton]
    rcases xv with rfl|rfl|rfl
    · exact Or.inl (d.one_z h hi hj ne et xe)
    · exact Or.inr (Or.inl ((d.diagram h).port_unique (by decide) (mem_filter.mp em).1 xe))
    exact Or.inr (Or.inr ((d.diagram h).port_unique (by decide) (mem_filter.mp em).1 xe))
  have := (card_le_card ub).trans (card_insert_le _ _)
  have := card_insert_le (insert (g 1) (P 1)) {insert (g 2) (P 2)}
  have := card_singleton (insert (g 2) (P 2))
  have := card_sdiff_add_card_inter J X
  have := card_le_card low
  have := card_sdiff_add_card_eq_card vj
  have := (d.diagram h).top_card
  have est := rk.trans (Exterior.rank_le (show J ∩ X ⊆ X from inter_subset_right) _)
  unfold Exterior.weight at est
  omega

theorem ordinary_plus (h : FiveHost H N A) (hi : i ∈ ({0,3} : Finset ℕ))
    (cl : ClassQ (W ∪ B)) (ws : verts W ⊆ ends N A g)
    (rk : 3 ≤ Exterior.rank (W ∪ B) (P 1 ∪ P 2 ∪ P j))
    (hj : j ∈ ({0,3} : Finset ℕ)) (ne : j ≠ i) :
    ClassQ (W ∪ (G).erase (D i)) := by
  let L := W ∪ (T).erase (D i)
  have a := d.diagram h
  have lin := d.linear_plus h cl ws
  have lt : L ⊆ W ∪ G := union_subset_union (Subset.refl _)
    ((erase_subset _ _).trans (subset_insert _ _))
  have li : IsL3 L := ⟨fun _ he => lin.card3 _ (lt he),
    fun _ he _ hf => lin.linear _ (lt he) _ (lt hf)⟩
  have nw : ∀ e ∈ W, Disjoint e V := fun _ he =>
    d.top_away.symm.mono_left (fun _ hx => ws (mem_verts_of_mem he hx))
  have on : ∀ e ∈ L, ∀ x ∈ e, x ∈ V → e ∈ (T).erase (D i) := fun _ he _ hx xv =>
    (mem_union.mp he).resolve_left (fun ew => disjoint_left.mp (nw _ ew) hx xv)
  have uniq : ∀ x ∈ V, ∀ e ∈ L, x ∈ e → ∀ f ∈ L, x ∈ f → e = f := by
    intro x xv e he xe f hf xf
    have et := on e he x xe xv
    have ft := on f hf x xf xv
    simp only [top,mem_insert,mem_singleton] at xv
    rcases xv with rfl|rfl|rfl
    · exact (d.one_z h hi hj ne et xe).trans (d.one_z h hi hj ne ft xf).symm
    all_goals
      exact (a.port_unique (by decide) (mem_filter.mp (mem_erase.mp et).2).1 xe).trans
        (a.port_unique (by decide) (mem_filter.mp (mem_erase.mp ft).2).1 xf).symm
  have base : ClassQ L := by
    apply peel li (show L ∩ (W ∪ B) ⊆ L from inter_subset_left) (cl.sub inter_subset_right)
    intro e he en
    have no : e ∉ W ∪ B := fun h => en (mem_inter.mpr ⟨he,h⟩)
    have et := (mem_erase.mp ((mem_union.mp he).resolve_left
      (fun ew => no (mem_union_left _ ew)))).2
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp (fun q => no (mem_union_right _ (a.off et q)))
    exact ⟨x,xe,fun _ hf xf => uniq _ xv _ hf xf _ he xe⟩
  have row : ∀ e ∈ L, (e ∩ V).card ≤ 1 := by
    intro e he
    rcases mem_union.mp he with ew|et
    · rw [disjoint_iff_inter_eq_empty.mp (nw _ ew),card_empty];decide
    exact a.row_linear (mem_filter.mp (mem_erase.mp et).2).1
  have diff : V ≠ D i := fun eq => model_top d.toFiveFrame
    (mem_insert_of_mem (eq.symm ▸ (mem_filter.mp (d.marked_mem h hi)).1))
  have eq : W ∪ (G).erase (D i) = insert V L := by
    ext e
    simp only [L,core,mem_union,mem_insert,mem_erase]
    grind
  rw [eq]
  have n12 : g 1 ≠ g 2 := pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  apply mix_class base a.top_card row (fun _ sub vj => d.count_aux h hi ws rk hj ne sub vj)
    (show g 1 ∈ V by simp [top]) (show g 2 ∈ V by simp [top]) n12
  intro u hu yu v hv zv
  have eq1 := a.port_unique (by decide) (mem_filter.mp (mem_erase.mp
    (on u hu _ yu (by simp [top]))).2).1 yu
  have eq2 := a.port_unique (by decide) (mem_filter.mp (mem_erase.mp
    (on v hv _ zv (by simp [top]))).2).1 zv
  have dis : Disjoint u v := by
    rw [eq1,eq2,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun h => (mem_insert.mp h).elim n12 (fun h =>
      disjoint_left.mp (d.single a.two).2.1 h (d.point (by decide)).1),
      fun h => disjoint_left.mp (d.single a.one).2.1 h (d.point (by decide)).1,a.d12⟩
  have bridge : ∀ e ∈ L, ¬ Disjoint u e → ¬ Disjoint v e → ¬ Disjoint e V → g 0 ∈ e := by
    intro e he ue ve ev
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp ev
    simp only [top,mem_insert,mem_singleton] at xv
    rcases xv with rfl|rfl|rfl
    · exact xe
    · exact (ve ((uniq _ (by simp [top]) _ hu yu _ he xe) ▸ dis.symm)).elim
    exact (ue ((uniq _ (by simp [top]) _ hv zv _ he xe) ▸ dis)).elim
  exact ⟨dis,fun e he eu ev et f hf fu fv ft => uniq _ (mem_insert_self _ _)
    _ he (bridge _ he eu ev et) _ hf (bridge _ hf fu fv ft)⟩

theorem ordinary (h : FiveHost H N A) (hi : i ∈ ({0,3} : Finset ℕ)) :
    ClassQ ((G).erase (D i)) := by
  obtain ⟨j,hj,ne⟩ := (show ∀ i ∈ ({0,3} : Finset ℕ), ∃ j ∈ ({0,3} : Finset ℕ), j ≠ i
    by decide) i hi
  have hr := (d.witness 1 2 (by decide)).1.ge.trans
    (Exterior.rank_mono B (show P 1 ∪ P 2 ⊆ P 1 ∪ P 2 ∪ P j from subset_union_left))
  simpa only [empty_union] using d.ordinary_plus h (W:=∅) hi
    (by rw [empty_union];exact d.exterior_class)
    (by simp [verts]) (by rw [empty_union];exact hr) hj ne

end JSP621.Score.CleanColumn
