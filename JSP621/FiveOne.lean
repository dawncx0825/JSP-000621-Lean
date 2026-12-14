module
public import JSP621.FiveBad
public import JSP621.FiveDoublePair
public import JSP621.FiveRank

/-! Opposite arms required for the single-double comparison are
disjoint off the rim. Use the pair test in each of two orientations. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Five FiveFrame
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α} {w : α} {i : ℕ}

theorem FiveFrame.off_through (a : FiveFrame N A g) (hi : i ∈ rim)
    (hw : w ∈ offPair N A g i) : ∃ u, {g i,w,u} ∈ N \ A := by
  obtain ⟨x,nw⟩ := mem_sdiff.mp hw
  obtain ⟨e,he,we⟩ := mem_biUnion.mp x
  obtain ⟨en,ie⟩ := mem_filter.mp he
  have sub := insert_subset ie (singleton_subset_iff.mpr we)
  have t := card_sdiff_add_card_eq_card sub
  rw [a.lin.card3 _ (mem_sdiff.mp en).1,card_pair
    (show g i ≠ w from fun eq => nw (eq ▸ (a.point hi).1))] at t
  obtain ⟨u,eq⟩ := card_eq_one.mp (show (e \ {g i,w}).card = 1 by omega)
  have same : ({g i,w,u} : Finset α) = e := by
    rw [←union_sdiff_of_subset sub,eq]
    ext x
    simp only [mem_insert,mem_union,mem_singleton]
    tauto
  exact ⟨u,same.symm ▸ en⟩

theorem FiveFrame.single_off (a : FiveFrame N A g) (hi : {i} ∈ groups N A g)
    (hw : w ∈ offPair N A g i) : ∃ u ∉ verts A, {g i,w,u} ∈ N \ A := by
  obtain ⟨n,dis,he⟩ := a.single hi
  obtain ⟨u,eq⟩ := card_eq_one.mp (show ((offPair N A g i).erase w).card = 1 by
    rw [card_erase_of_mem hw,n])
  have same := insert_erase hw
  rw [eq] at same
  rw [←same] at he dis
  exact ⟨u,disjoint_left.mp dis (by simp),he⟩

theorem FiveHost.one_disjoint (h : FiveHost H N A) (a : FiveFrame N A g)
    (eq : doubles N A g = {{3,4}} ∨ doubles N A g = {{2,5}}) :
    Disjoint (offPair N A g 0) (offPair N A g 3) := by
  apply disjoint_left.mpr
  intro w hw hw'
  have sing : {0} ∈ groups N A g := by
    rw [a.groups_eq]
    rcases eq with e|e <;> rw [e] <;> decide
  obtain ⟨u,hu,hf⟩ := a.single_off sing hw
  obtain ⟨v,hl⟩ := a.off_through ( by decide +kernel) hw'
  have wo := (mem_sdiff.mp hw).2
  have cl : ClassQ (pair N A g w) := by
    apply pair_class a wo
    intro e he ie je
    have m := double_trace a he (i:=1) (j:=2) ( by decide +kernel) ( by decide +kernel) ( by decide +kernel) ie je
    rcases eq with eq|eq
    · rw [eq] at m
      exact ( by decide +kernel : ({1,2} : Finset ℕ) ∉ ({{3,4}} : System ℕ)) m
    rw [eq] at m
    exact ( by decide +kernel : ({1,2} : Finset ℕ) ∉ ({{2,5}} : System ℕ)) m
  obtain ⟨ck,_,_,split⟩ := pair_split a h.first h.sz wo hu hf hl cl
    (h.rim _ a 0 ( by decide +kernel)) h.val
  rcases eq with eq|eq
  · exact pair_short a wo cl ck eq
  exact pair_cross a cl split (i:=2) (j:=5) (by rw [eq];simp) ( by decide +kernel) ( by decide +kernel)

set_option maxHeartbeats 1400000 in
theorem FiveHost.both_disjoint (h : FiveHost H N A) (a : FiveFrame N A g)
    (eq : doubles N A g = {{3,4}}) :
    Disjoint (offPair N A g 0) (offPair N A g 3) ∧
    Disjoint (offPair N A g 1) (offPair N A g 2) := by
  refine ⟨h.one_disjoint a (.inl eq),?_⟩
  have rot := a.rotated (k:=3) ( by decide +kernel)
  have lab := rotation (k:=3) ( by decide +kernel)
  have inj : Set.InjOn (image (rotate 3)) ↑opposition := by
    intro i hi j hj
    have sub : ∀ r ∈ opposition, r ⊆ verts five := by decide +kernel
    exact (image_eq_image_iff_of_injOn lab.inj (sub i hi) (sub j hj)).mp
  have rd : doubles N A (g ∘ rotate 3) = {{2,5}} := by
    apply (image_eq_image_iff_of_injOn inj rot.matching.1 ( by decide +kernel)).mp
    rw [doubles_map N A g lab ( by decide +kernel),eq]
    decide
  have both := h.one_disjoint rot (.inr rd)
  simp only [offPair,armAt,Function.comp_apply,show rotate 3 0 = 1 by decide +kernel,
    show rotate 3 3 = 2 by decide +kernel] at both ⊢
  exact both

end JSP621.Score
