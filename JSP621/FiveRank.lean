module
public import JSP621.FiveRotate
public import JSP621.Splice

/-! Pair coordinates in the exterior. The joint lower bound only uses
the gap-one inequality, so it also applies without essentiality. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {i j : ℕ} {I : Finset ℕ} {e : Finset α}

def armAt (N A : System α) (g : ℕ → α) (i : ℕ) : Finset α :=
  ((N \ A).filter (g i ∈ ·)).biUnion id

def offPair (N A : System α) (g : ℕ → α) (i : ℕ) : Finset α :=
  armAt N A g i \ verts A

theorem arm_eq (a : FiveFrame N A g) (hi : i ∈ rim) (he : e ∈ N \ A) (hit : g i ∈ e) :
    armAt N A g i = e := by
  have eq : (N \ A).filter (g i ∈ ·) = {e} := by
    ext f
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => (a.arm hi).unique h ⟨he,hit⟩,fun q => q.symm ▸ And.intro he hit⟩
  rw [armAt,eq,singleton_biUnion]
  rfl

theorem single (a : FiveFrame N A g) (hi : {i} ∈ groups N A g) :
    (offPair N A g i).card = 2 ∧ Disjoint (offPair N A g i) (verts A) ∧
    insert (g i) (offPair N A g i) ∈ N \ A := by
  have ir := group_sub hi (mem_singleton_self i)
  obtain ⟨S,sz,dis,h⟩ := a.single_arm hi
  have eq : offPair N A g i = S := by
    rw [offPair,a.arm_eq ir h (mem_insert_self _ _)]
    ext x
    rw [mem_sdiff,mem_insert]
    exact ⟨fun p => p.1.resolve_left (fun q => p.2 (q.symm ▸ (a.point ir).1)),
      fun hx => ⟨Or.inr hx,disjoint_left.mp dis hx⟩⟩
  rw [eq]
  exact ⟨sz,dis,h⟩

theorem exterior_class (a : FiveFrame N A g) : ClassQ (del N (verts A)) := by
  have sub := singleton_subset_iff.mpr (a.point (by decide : 0 ∈ rim)).1
  exact (a.del_ok _ (by decide : 0 ∈ rim)).1.sub
    (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.mono_right sub⟩)

theorem distinct (a : FiveFrame N A g) (hi : {i} ∈ groups N A g)
    (hj : {j} ∈ groups N A g) (ne : i ≠ j) : offPair N A g i ≠ offPair N A g j := by
  obtain ⟨sz,_,h⟩ := a.single hi
  obtain ⟨_,dis,k⟩ := a.single hj
  intro eq
  have ir := group_sub hi (mem_singleton_self i)
  have jr := group_sub hj (mem_singleton_self j)
  have dif : insert (g i) (offPair N A g i) ≠ insert (g j) (offPair N A g j) := by
    intro q
    have mem : g i ∈ insert (g j) (offPair N A g j) := q ▸ mem_insert_self _ _
    have same := (mem_insert.mp mem).resolve_right
      (fun hx => disjoint_left.mp dis hx (a.point ir).1)
    have u : rim ⊆ seven := by decide
    exact ne (a.inj (u ir) (u jr) same)
  have lim := a.lin.linear _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1 dif
  have := (card_le_card (subset_inter (subset_insert (g i) (offPair N A g i))
    (by rw [eq];exact subset_insert _ _))).trans lim
  omega

theorem joint_rank (la : Label five A g) (sub : A ⊆ N)
    (gap : ∀ C ⊆ N, C.Nonempty → C.card + 1 ≤ (verts C).card) (P : ℕ → Finset α)
    (sing : ∀ i ∈ I, i ∈ rim ∧ Disjoint (P i) (verts A) ∧ insert (g i) (P i) ∈ N \ A) :
    (I.card : ℤ) - 1 ≤ rank (del N (verts A)) (I.biUnion P) := by
  obtain ⟨J,hj,hv⟩ := rank_attained (del N (verts A)) (I.biUnion P)
  let f := fun i => insert (g i) (P i)
  have iv : ∀ i ∈ I, i ∈ verts five := fun i hi =>
    (show rim ⊆ verts five by decide) (sing i hi).1
  have on : ∀ i ∈ I, g i ∈ verts A := fun i h => la.vertex (iv i h)
  have inj : Set.InjOn f ↑I := by
    intro i hi j hq eq
    have ip : g i ∈ f j := eq ▸ mem_insert_self _ _
    exact la.inj (iv i hi) (iv j hq) ((mem_insert.mp ip).resolve_right
      (fun h => disjoint_left.mp (sing j hq).2.1 h (on _ hi)))
  have sj : J ⊆ N := hj.trans (del_subset _ _)
  have sf : I.image f ⊆ N \ A := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (sing i hi).2.2
  have ca : A.card = 5 := la.card.symm.trans (by decide)
  have va : (verts A).card = 7 := la.points.symm.trans (by decide)
  have dis : Disjoint A (I.image f) :=
    disjoint_sdiff_self_right.mono_right sf
  have far : Disjoint (A ∪ I.image f) J := by
    apply disjoint_left.mpr
    intro e he ej
    have out := (mem_filter.mp (hj ej)).2
    rcases mem_union.mp he with ea|ef
    · rw [← la.eq] at ea
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ea
      obtain ⟨i,hi⟩ := (show ∀ r ∈ five, r.Nonempty by decide) r hr
      exact disjoint_left.mp out (mem_image_of_mem _ hi) (la.vertex (mem_verts_of_mem hr hi))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ef
    exact disjoint_left.mp out (mem_insert_self _ _) (on _ hi)
  have low := gap _ (union_subset (union_subset sub (sf.trans sdiff_subset)) sj)
    ((show A.Nonempty from card_pos.mp (by omega)).mono (subset_union_left.trans subset_union_left))
  rw [card_union_of_disjoint far,card_union_of_disjoint dis,card_image_of_injOn inj] at low
  have vs : verts (A ∪ I.image f ∪ J) ⊆ verts A ∪ (support J ∪ I.biUnion P) := by
    rw [verts_union,verts_union]
    refine union_subset (union_subset subset_union_left ?_) (subset_union_left.trans subset_union_right)
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rcases mem_insert.mp xe with rfl|xp
    · exact mem_union_left _ (on _ hi)
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,xp⟩))
  have := low.trans ((card_le_card vs).trans (card_union_le _ _))
  unfold Exterior.weight at hv
  omega

theorem rank_lower (a : FiveFrame N A g)
    (gap : ∀ C ⊆ N, C.Nonempty → C.card + 1 ≤ (verts C).card)
    (sing : ∀ i ∈ I, {i} ∈ groups N A g) :
    (I.card : ℤ) - 1 ≤ rank (del N (verts A)) (I.biUnion (offPair N A g)) :=
  joint_rank a.label a.sub gap _ fun i hi =>
    ⟨group_sub (sing i hi) (mem_singleton_self _),(a.single (sing _ hi)).2⟩

end JSP621.Score.FiveFrame
