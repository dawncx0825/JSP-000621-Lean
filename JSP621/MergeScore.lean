module
public import JSP621.MergeLeaf

/-!
Score control after identifying incompatible points. If a block does
not use the common point internally, at most one base edge uses it.
That edge determines a consistent choice of its original label.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Packing Score Block
variable {α : Type*} [DecidableEq α] {H C : System α} {x y : α} {a : Occ α}

/-- Choose a single preimage for every vertex of a block. -/
theorem lift_labels (hc : InA C) (hn : InA (merged C x y)) (cr : Critical C)
    (hx : x ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y)
    (ha : Valid (merged C x y) (merged C x y) a) (hout : x ∉ a.2) :
    ∃ σ : α → α, (∀ z ∈ verts (merged C x y), send x y (σ z) = z) ∧
      (∀ z ∈ a.2, σ z = z) ∧
      ∀ e ∈ C, e.image (send x y) ∈ a.1 → (e.image (send x y)).image σ = e := by
  classical
  let R := ∃ f ∈ C, f.image (send x y) ∈ a.1 ∧ y ∈ f
  let σ := fun z => if z = x ∧ R then y else z
  refine ⟨σ,?_,?_,?_⟩
  · intro z hz
    rw [support hx ne] at hz
    have hy := (mem_erase.mp hz).1
    unfold σ
    split
    · rename_i h
      simp [send,h.1]
    simp [send,hy]
  · intro z hz
    have h : z ≠ x := fun h => hout (h ▸ hz)
    simp [σ,h]
  intro e he hb
  have inv : ∀ z ∈ e, σ (send x y z) = z := by
    intro z hz
    by_cases hy : z = y
    · have hr : R := ⟨e,he,hb,hy ▸ hz⟩
      simp [σ,send,hy,hr]
    by_cases hx' : z = x
    · have hex : x ∈ e := hx' ▸ hz
      have hix : x ∈ e.image (send x y) :=
        mem_image.mpr ⟨x,hex,by simp [send,ne]⟩
      have low := ha.end_one (mem_sdiff.mpr ⟨mem_verts_of_mem hb hix,hout⟩)
      have hno : ¬ R := by
        rintro ⟨f,hf,hbf,hyf⟩
        have hfx : x ∈ f.image (send x y) := mem_image.mpr ⟨y,hyf,by simp [send]⟩
        have hsame := card_le_one.mp low _ (mem_filter.mpr ⟨hb,hix⟩) _
          (mem_filter.mpr ⟨hbf,hfx⟩)
        have hef : e = f := edge_inj hc.edges_nonempty cr hi he hf hsame
        have h3 : (e.image (send x y)).card = e.card :=
          (hn.1.card3 _ (mem_image_of_mem _ he)).trans (hc.1.card3 _ he).symm
        exact ne ((card_image_iff.mp h3) hex (hef.symm ▸ hyf)
          (by simp [send,ne]))
      simp [σ,send,hy,hno]
    simp [σ,send,hy,hx']
  rw [image_image]
  exact (image_congr (g := id) inv).trans image_id

/-- Recover the occurrence, with the same interior and an exact
description of the preimage of its base. -/
theorem lift_occ (hc : InA C) (hn : InA (merged C x y)) (cr : Critical C)
    (hx : x ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y)
    (ha : Valid (merged C x y) (merged C x y) a) (hout : x ∉ a.2) :
    ∃ B, Valid C C (B,a.2) ∧ ∀ e ∈ C, e.image (send x y) ∈ a.1 → e ∈ B := by
  obtain ⟨σ,hσ,fixσ,back⟩ := lift_labels hc hn cr hx ne hi ha hout
  have hs : a.1.image (image σ) ⊆ C := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨c,hc',rfl⟩ := mem_image.mp (ha.2.1 hb)
    rw [back _ hc' hb]
    exact hc'
  refine ⟨a.1.image (image σ),⟨hs,hs,?_⟩,fun e he hm => mem_image.mpr
    ⟨_,hm,back _ he hm⟩⟩
  obtain ⟨_,hb,k,g,hg,he,hi'⟩ := ha
  rw [he] at hb
  have mem : ∀ i ∈ ends ∪ interior, g i ∈ verts (merged C x y) := by
    intro i h
    rw [← (incidence k).2.1] at h
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp h
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hi)
  refine ⟨k,σ ∘ g,?_,?_,?_⟩
  · intro i h j hj heq
    exact hg h hj ((hσ _ (mem i h)).symm.trans
      ((congrArg (send x y) heq).trans (hσ _ (mem j hj))))
  · change image (image σ) a.1 = _
    rw [he]
    unfold edges
    rw [image_image]
    exact image_congr fun e _ => image_image
  · change a.2 = _
    rw [hi']
    unfold inside
    apply image_congr
    intro i hi
    exact (fixσ _ (hi'.symm ▸ mem_image_of_mem g hi)).symm

theorem unscored (hc : InA C) (hn : InA (merged C x y)) (cr : Critical C)
    (hx : x ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y) (blank : Blank C)
    (ha : Valid (merged C x y) (merged C x y) a) (hout : x ∉ a.2) :
    score (merged C x y) a.1 a.2 = 0 := by
  obtain ⟨B,hv,back⟩ := lift_occ hc hn cr hx ne hi ha hout
  let F := fun i : Position α => (⟨i.1.image (send x y),i.2⟩ : Position α)
  have hs : (positions (C \ B) a.2).image F ⊆ positions (merged C x y \ a.1) a.2 := by
    intro i hi
    obtain ⟨⟨e,z⟩,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hz⟩ := mem_sigma.mp hm
    obtain ⟨he,hb⟩ := mem_sdiff.mp he
    obtain ⟨hz,hi⟩ := mem_inter.mp hz
    have hy : z ≠ y := (mem_erase.mp (support hx ne ▸ ha.support hi)).1
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ he,fun h => hb (back e he h)⟩,
      mem_inter.mpr ⟨mem_image.mpr ⟨z,hz,by simp [F,send,hy]⟩,hi⟩⟩
  have hinj : Set.InjOn F ↑(positions (C \ B) a.2) := by
    rintro ⟨e,z⟩ he ⟨f,w⟩ hf h
    have hef : e = f := edge_inj hc.edges_nonempty cr hi
      (mem_sdiff.mp (mem_sigma.mp he).1).1 (mem_sdiff.mp (mem_sigma.mp hf).1).1
      (congrArg Sigma.fst h)
    have hzw : z = w := congrArg (fun p : Position α => p.2) h
    rw [hef,hzw]
  have h := card_le_card hs
  rw [card_image_of_injOn hinj] at h
  exact Nat.sub_eq_zero_of_le ((blank.low hv).trans h)

theorem score_bound (hc : InA C) (hn : InA (merged C x y)) (cr : Critical C)
    (hx : x ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y) (blank : Blank C)
    {P : Finset (Occ α)} (hp : Maximizing (merged C x y) (merged C x y) P) :
    amount (merged C x y) P ≤ 2 := by
  have inside : ∀ a ∈ P, x ∈ a.2 := by
    intro d hd
    by_contra h
    exact (hp.2.1 d hd).ne' (unscored hc hn cr hx ne hi blank (hp.1.1 d hd) h)
  have hcard : P.card ≤ 1 := card_le_one.mpr fun d hd e he =>
    by_contra fun h => disjoint_left.mp (hp.1.2 hd he h) (inside d hd) (inside e he)
  have h : amount (merged C x y) P ≤ ∑ _d ∈ P, 2 :=
    sum_le_sum fun _ _ => Nat.sub_le _ _
  rw [sum_const,smul_eq_mul] at h
  omega

/-- A zero-score piece of potential at least one cannot admit a
class-preserving identification of incompatible points. -/
theorem not_class (first : FirstQ H) (small : size C ≤ size H)
    (hc : InA C) (cr : Critical C) (co : Connected C)
    (hx : x ∈ verts C) (hy : y ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y)
    (blank : Blank C) (pos : 1 ≤ value unitCost C) : ¬ ClassQ (merged C x y) := by
  intro hn
  obtain ⟨hsize,hval⟩ := counts hc.edges_nonempty cr hx hy ne hi
  have hcore := first.smaller (merged C x y) hn (by omega) _ (Subset.refl _)
    (critical hc.edges_nonempty cr hi) (connected co x y)
  obtain ⟨P,hp⟩ := exists_maximizing (merged C x y) (merged C x y)
  have := score_bound hc hn.1 cr hx ne hi blank hp
  rcases (hcore P hp).1 with hb|⟨hb,_,_⟩
  · unfold excess at hb
    omega
  omega

/-- It suffices that the old host has zero score and all contacts with
the piece are at leaves of the piece. -/
theorem blank_of_leaf_boundary (hh : Blank H) (sub : C ⊆ H)
    (boundary : ∀ e ∈ H \ C, ∀ z ∈ e, deg C z ≤ 1) : Blank C := by
  intro Q hQ
  apply sum_eq_zero
  intro a ha
  have hv := hQ.1 a ha
  have hv' : Valid H H a := ⟨hv.1.trans sub,hv.2.1.trans sub,hv.2.2⟩
  have hs : positions (H \ a.1) a.2 ⊆ positions (C \ a.1) a.2 := by
    intro i hi
    obtain ⟨he,hz⟩ := mem_sigma.mp hi
    obtain ⟨he,hb⟩ := mem_sdiff.mp he
    refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨?_,hb⟩,hz⟩
    by_contra h
    have := boundary _ (mem_sdiff.mpr ⟨he,h⟩) _ (mem_inter.mp hz).1
    have := hv.degree (mem_inter.mp hz).2
    omega
  exact Nat.sub_eq_zero_of_le ((hh.low hv').trans (card_le_card hs))

theorem host_obstruction (first : FirstQ H) (blank : Blank H) (sub : C ⊆ H)
    (cr : Critical C) (co : Connected C) (pos : 1 ≤ value unitCost C)
    (boundary : ∀ e ∈ H \ C, ∀ z ∈ e, deg C z ≤ 1)
    (hx : x ∈ verts C) (hy : y ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y) :
    ¬ ClassQ (merged C x y) :=
  not_class first (size_sub sub) (first.cl.1.mono sub) cr co hx hy ne hi
    (blank_of_leaf_boundary blank sub boundary) pos

end JSP621.Merge
