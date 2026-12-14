module
public import JSP621.MarkForm
public import JSP621.HingeTouch
public import JSP621.HingeLift
public import JSP621.CrownClass
public import JSP621.CrownTrap
public import JSP621.BundleLeaf

/-! Keep the designated pairs independent at each ordinary expansion. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {K O G B S R : System α} {t X : Finset α}
  {J : Finset α → Finset α}

structure Move (K O L U : System α) (X : Finset α) : Prop where
  next : Markable L U
  step : (K \ O).card = (L \ U).card + 1
  size_eq : size L = size K + 5
  keep : verts L ⊆ X ∪ verts K
  value_eq : value unitCost L = value unitCost K - 1
  carry : ∀ F ∈ O, ∀ y ∈ F, deg K y = 1 → (∀ e ∈ K \ O, (e ∩ F).card ≤ 1) →
    F ∈ U ∧ deg L y = 1 ∧ ∃ B ⊆ O,
      (∀ a, Valid U L a → a.1 ⊆ B → score L a.1 a.2 ≤ score K a.1 a.2) ∧
      (∀ a, Valid U L a → score L a.1 a.2 = 2 → ¬a.1 ⊆ B → F ∈ a.1) ∧
      (∀ a, Valid U L a → 0 < score L a.1 a.2 → ¬a.1 ⊆ B →
        ∀ b, Valid U L b → 0 < score L b.1 b.2 → ¬b.1 ⊆ B → ¬ Disjoint a.2 b.2)
  back : MarkedBound L U → MarkedBound K O

theorem restore_degree (sg : Disjoint S G) (rg : Disjoint R G)
    (load : ∀ x, deg S x ≤ deg R x)
    {a : Occ α} (ha : a.1 ⊆ G) : score (R ∪ G) a.1 a.2 ≤ score (S ∪ G) a.1 a.2 := by
  have ds : (S ∪ G) \ G = S := by
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp sg h⟩⟩
  have dr : (R ∪ G) \ G = R := by
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp rg h⟩⟩
  have as' := positions_add (show G ⊆ S ∪ G from subset_union_right) ha a.2
  have ar := positions_add (show G ⊆ R ∪ G from subset_union_right) ha a.2
  rw [ds,incidence_degree (D := S)] at as'
  rw [dr,incidence_degree (D := R)] at ar
  have h := sum_le_sum (s := a.2) (fun x _ => load x)
  unfold score
  omega

theorem Markable.move (d : Markable K O)
    (r : Reserved (K \ O) O J) (ht : t ∈ K \ O)
    (bg : B ⊆ G) (bo : B ⊆ O) (eq : K = S ∪ G)
    (res : G \ B = (K \ O).erase t)
    (sg : Disjoint S G) (rg : Disjoint R G)
    (cl : ClassQ (R ∪ B)) (co : Connected (R ∪ G)) (cr : Critical (R ∪ G))
    (reserve : ∀ e ∈ (K \ O).erase t, ∀ f ∈ R, ¬ J e ⊆ f)
    (load : ∀ x, deg S x ≤ deg R x) (inc : verts R ⊆ X ∪ verts K)
    (safe : ∀ F ∈ O, ∀ y ∈ F, deg K y = 1 → (t ∩ F).card ≤ 1 →
      F ∈ B ∧ y ∉ verts R)
    (counts : size (R ∪ G) = size K + 5 ∧ value unitCost (R ∪ G) = value unitCost K - 1)
    (unique : ∀ a, Valid (R ∪ B) (R ∪ G) a → 0 < score (R ∪ G) a.1 a.2 → ¬a.1 ⊆ B →
      ∀ b, Valid (R ∪ B) (R ∪ G) b → 0 < score (R ∪ G) b.1 b.2 → ¬b.1 ⊆ B →
      ¬ Disjoint a.2 b.2)
    (full : ∀ a, Valid (R ∪ B) (R ∪ G) a → score (R ∪ G) a.1 a.2 = 2 → ¬a.1 ⊆ B →
      G = B ∧ G ⊆ a.1 ∧ ∀ b, Valid (R ∪ B) (R ∪ G) b → ¬ Disjoint a.2 b.2) :
    Move K O (R ∪ G) (R ∪ B) X := by
  have diff : (R ∪ G) \ (R ∪ B) = (K \ O).erase t := by
    rw [← res]
    ext e
    simp only [mem_sdiff,mem_union]
    constructor
    · tauto
    intro h
    exact ⟨Or.inr h.1,not_or.mpr ⟨disjoint_right.mp rg h.1,h.2⟩⟩
  have step : (K \ O).card = ((R ∪ G) \ (R ∪ B)).card + 1 := by
    rw [diff,card_erase_add_one ht]
  have gk : G ⊆ K := eq.symm ▸ subset_union_right
  refine ⟨⟨union_subset_union (Subset.refl _) bg,cl,cr,co,?_,?_,J,?_⟩,step,counts.1,?_,counts.2,?_,?_⟩
  · intro e he
    exact (mem_union.mp he).elim (fun h => cl.1.1.card3 _ (mem_union_left _ h))
      (fun h => d.triples _ (gk h))
  · have := d.few
    omega
  · rw [diff]
    refine ⟨r.1.mono (coe_subset.mpr (erase_subset _ _)),?_⟩
    intro e he
    obtain ⟨s,n,ex⟩ := r.2 _ (mem_of_mem_erase he)
    refine ⟨s,n,fun f hf => ?_⟩
    exact (mem_union.mp hf).elim (reserve e he f) (fun h => ex f (bo h))
  · rw [verts_union]
    exact union_subset inc ((verts_mono gk).trans subset_union_right)
  · intro F fo y yf dy lim
    obtain ⟨fb,away⟩ := safe F fo y yf dy (lim _ ht)
    have fu : F ∈ R ∪ G := mem_union_right _ (bg fb)
    refine ⟨mem_union_right _ fb,?_,B,bo,?_,fun a va sa no =>
      (full a va sa no).2.1 (bg fb),unique⟩
    · have sub : (R ∪ G).filter (y ∈ ·) ⊆ K.filter (y ∈ ·) := by
        intro e he
        obtain ⟨hm,hy⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨gk ((mem_union.mp hm).resolve_left
          (fun er => away (mem_verts_of_mem er hy))),hy⟩
      exact le_antisymm ((card_le_card sub).trans dy.le)
        (card_pos.mpr ⟨_,mem_filter.mpr ⟨fu,yf⟩⟩)
    intro a va ha
    rw [eq]
    exact restore_degree sg rg load (ha.trans bg)
  intro h
  refine h.restore step counts.2 (fun a => a.1 ⊆ B) ?_ unique ?_
  · intro a va ha
    refine ⟨⟨ha.trans bo,(ha.trans bg).trans gk,va.2.2⟩,?_⟩
    rw [eq]
    exact restore_degree sg rg load (ha.trans bg)
  intro a va sa bad
  obtain ⟨e,_,all⟩ := full _ va sa bad
  exact ⟨by simp [e],all⟩

theorem avoiding_pair {i j k : α} (hc : X.card = 2) (no : i ∉ X)
    (hne : X ≠ {j,k}) : ¬ X ⊆ {i,j,k} := by
  intro hs
  have s : X ⊆ {j,k} :=
    fun x hx => (mem_insert.mp (hs hx)).resolve_left (fun h => no (h ▸ hx))
  exact hne (eq_of_subset_of_card_le s ((card_le_two).trans hc.ge))

theorem reserved_vertices (r : Reserved (K \ O) O J) (e : Finset α) (he : e ∈ K \ O) :
    J e ⊆ verts K := (r.2 _ he).1.trans (fun _ h => mem_verts_of_mem (mem_sdiff.mp he).1 h)

end JSP621.Score
