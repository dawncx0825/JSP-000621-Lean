module
public import JSP621.CopyMap

/-! Extending the labels of a first copy to a union. No choice of
coordinates for the second copy is required. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Obstruction.Overlap
variable {α : Type*} [DecidableEq α] {A B : System α} {S : System ℕ} {g : ℕ → α}

private theorem extend_points {V W : Finset ℕ} {U : Finset α}
    (inj : Set.InjOn g ↑V) (sub : V.image g ⊆ U)
    (dis : Disjoint V W) (size : U.card = V.card + W.card) :
    ∃ f : ℕ → α, Set.InjOn f ↑(V ∪ W) ∧ (V ∪ W).image f = U ∧
      ∀ i ∈ V, f i = g i := by
  let R := U \ V.image g
  have eq : W.card = R.card := by
    unfold R
    rw [card_sdiff_of_subset sub,card_image_of_injOn inj,size]
    omega
  let b := equivOfCardEq eq
  let f := fun i => if h : i ∈ W then (b ⟨i,h⟩).val else g i
  have old : ∀ i ∈ V, f i = g i := fun i hi => dite_eq_right (disjoint_left.mp dis hi)
  have new : ∀ i ∈ W, f i ∈ R := by
    intro i hi
    simp only [f,dite_eq_left hi]
    exact (b ⟨i,hi⟩).property
  have sep : ∀ i ∈ V, ∀ j ∈ W, f i ≠ f j := by
    intro i hi j hj same
    rw [old i hi] at same
    exact (mem_sdiff.mp (new j hj)).2 (same ▸ mem_image_of_mem g hi)
  refine ⟨f,?_,?_,old⟩
  · intro i hi j hj same
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [old i hi,old j hj] at same
      exact inj hi hj same
    · exact (sep i hi j hj same).elim
    · exact (sep j hj i hi same.symm).elim
    simp only [f,dite_eq_left hi,dite_eq_left hj] at same
    exact congrArg Subtype.val (b.injective (Subtype.ext same))
  rw [image_union,show V.image f = V.image g from image_congr old]
  have fresh : W.image f = R := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact new i hi
    intro x hx
    obtain ⟨⟨i,hi⟩,same⟩ := b.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i,hi,by simp only [f,dite_eq_left hi,same]⟩
  rw [fresh];exact union_sdiff_of_subset sub

theorem Label.extend (d : Label S A g) {W : Finset ℕ} (dis : Disjoint (verts S) W)
    (size : (verts (A ∪ B)).card = (verts S).card + W.card) :
    ∃ D : System ℕ, ∃ f : ℕ → α, Label S A f ∧ Label D B f ∧ Label (S ∪ D) (A ∪ B) f ∧
      verts (S ∪ D) = verts S ∪ W ∧ ∀ i ∈ verts S, f i = g i := by
  obtain ⟨f,inj,pts,same⟩ := extend_points d.inj
    (show (verts S).image g ⊆ verts (A ∪ B) from d.support.symm ▸ verts_mono subset_union_left)
    dis size
  let V := verts S ∪ W
  have eqA : S.image (image f) = A := by
    rw [← d.eq]
    exact image_congr fun e he => image_congr fun i hi => same i (mem_verts_of_mem he hi)
  let D := V.powerset.filter fun e => e.image f ∈ B
  have sD : verts D ⊆ V := by
    intro i hi
    obtain ⟨e,he,ie⟩ := in_verts_iff.mp hi
    exact mem_powerset.mp (mem_filter.mp he).1 ie
  have eqB : D.image (image f) = B := by
    refine Subset.antisymm ?_ ?_
    · intro e he
      obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hr).2
    intro e he
    let r := V.filter (fun i => f i ∈ e)
    have eq : r.image f = e := by
      refine Subset.antisymm ?_ ?_
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      intro x hx
      have mem := mem_verts_of_mem (mem_union_right A he) hx
      rw [← pts] at mem
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),eq.symm ▸ he⟩,eq⟩
  have s : verts (S ∪ D) ⊆ V := by rw [verts_union];exact union_subset subset_union_left sD
  have lab : Label (S ∪ D) (A ∪ B) f :=
    ⟨inj.mono (coe_subset.mpr s),by rw [image_union,eqA,eqB]⟩
  refine ⟨D,f,⟨inj.mono (coe_subset.mpr subset_union_left),eqA⟩,
    ⟨inj.mono (coe_subset.mpr sD),eqB⟩,lab,eq_of_subset_of_card_le s ?_,same⟩
  rw [lab.points,size]
  exact card_union_le _ _

end JSP621.Score
