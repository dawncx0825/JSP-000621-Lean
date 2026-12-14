module
public import JSP621.TerminalCore
public import JSP621.Forget
public import JSP621.ThreeLinks

/-! Ordinary insertion at a leaf. Three of the four old arm positions
are paid by the inserted edge. The remaining position is absorbed by
robustness, even if the two arms shared an exterior point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K C : System α} {x y t : α}
  {f l T V : Finset α}

theorem Terminal.load (a : Terminal H G f l x y t) (ha : InA H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (vs : V ⊆ verts G) :
    (positions H V).card ≤ (positions G V).card + (T ∩ V).card + 1 := by
  have d := a.data
  have nx : x ∉ V := fun h => disjoint_left.mp d.fresh (vs h) (by simp)
  have ny : y ∉ V := fun h => disjoint_left.mp d.fresh (vs h) (by simp)
  have ef : f ∩ V = f.erase x ∩ V := by ext w; simp only [mem_inter,mem_erase];grind
  have el : l ∩ V = l.erase y ∩ V := by ext w; simp only [mem_inter,mem_erase];grind
  have off : T \ V ⊆ (f.erase x \ V) ∪ (l.erase y \ V) := by
    intro w hw
    obtain ⟨hw,nw⟩ := mem_sdiff.mp hw
    exact (mem_union.mp (ts hw)).elim (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,nw⟩))
      (fun h => mem_union_right _ (mem_sdiff.mpr ⟨h,nw⟩))
  have n₁ := (card_le_card off).trans (card_union_le _ _)
  have n₂ := card_sdiff_add_card_inter (f.erase x) V
  have n₃ := card_sdiff_add_card_inter (l.erase y) V
  have n₄ := card_sdiff_add_card_inter T V
  rw [card_erase_of_mem d.xf,ha.1.card3 _ a.sub.1] at n₂
  rw [card_erase_of_mem d.yl,ha.1.card3 _ a.sub.2.1] at n₃
  have add : ∀ (e : Finset α) (M : System α), (positions (insert e M) V).card ≤
      (e ∩ V).card + (positions M V).card := by
    intro e M
    unfold positions
    rw [card_sigma,card_sigma]
    by_cases h : e ∈ M
    · rw [insert_eq_of_mem h];omega
    rw [sum_insert h]
  have ht := add {t,x,y} (insert f (insert l G))
  have sh := a.shape
  unfold Leaf.swap at sh
  rw [← sh,disjoint_iff_inter_eq_empty.mp (d.fresh.symm.mono_right vs),card_empty] at ht
  have hf := add f (insert l G)
  have hl := add l G
  rw [ef] at hf
  rw [el] at hl
  omega

private theorem pos_sdiff {B D : System α} (sub : B ⊆ D) (V : Finset α) :
    (positions (D \ B) V).card + (positions B V).card = (positions D V).card := by
  unfold positions
  rw [card_sigma,card_sigma,card_sigma,sum_sdiff sub]

theorem Terminal.budget (a : Terminal H G f l x y t) (ha : InA H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (tn : T ∉ G)
    (hk : K ⊆ insert T G) (tk : T ∈ K) (hc : C ∈ comps K) (vs : V ⊆ verts C)
    (vg : V ⊆ verts G) :
    (positions H V).card ≤ (positions C V).card + (positions (G \ K) V).card + 1 := by
  have low := a.load ha ts n vg
  have sc : positions K V ⊆ positions C V := by
    intro i hi
    obtain ⟨he,hp⟩ := mem_sigma.mp hi
    exact mem_sigma.mpr ⟨(isClosedIn_of_mem_comps hc).2 _ he
      (not_disjoint_iff.mpr ⟨_,(mem_inter.mp hp).1,vs (mem_inter.mp hp).2⟩),hp⟩
  have kc : (positions K V).card + (positions (G \ K) V).card =
      (T ∩ V).card + (positions G V).card := by
    have et : insert T G \ K = G \ K := by ext e;simp only [mem_insert,mem_sdiff];grind
    have h := pos_sdiff hk V
    rw [et] at h
    unfold positions at *
    rw [card_sigma (s := insert T G),sum_insert tn] at h
    rw [card_sigma (s := G)]
    omega
  have := card_le_card sc
  omega

theorem Terminal.packing (a : Terminal H G f l x y t) (ha : InA H) (rob : Robust H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (tn : T ∉ G)
    (hk : K ⊆ insert T G) (tk : T ∈ K) (hc : C ∈ comps K)
    {Q : Finset (Occ α)} (hq : Family G C Q) :
    amount C Q ≤ (incidences G C).card := by
  let J := G \ K
  have loc : ∀ b ∈ Q, score C b.1 b.2 ≤ (positions J b.2).card := by
    intro b hb
    have h := hq.1 _ hb
    have vg : b.2 ⊆ verts G := (show Valid G G b from ⟨h.1,h.1,h.2.2⟩).support
    have hv : Valid H H b := ⟨h.1.trans a.sub.2.2,h.1.trans a.sub.2.2,h.2.2⟩
    have := rob _ hv
    have := pos_sdiff hv.2.1 b.2
    have := pos_sdiff h.2.1 b.2
    have := a.budget ha ts n tn hk tk hc h.support vg
    unfold score J
    omega
  have hd : (Q : Set (Occ α)).PairwiseDisjoint (fun b => positions J b.2) :=
    disjoint_positions _ hq.2
  have le : Q.biUnion (fun b => positions J b.2) ⊆ incidences G C := by
    intro i hi
    obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hi
    obtain ⟨hi,hm⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨sdiff_subset_sdiff (Subset.refl G) (isClosedIn_of_mem_comps hc).1 hi,
      inter_subset_inter (Subset.refl _) (hq.1 _ hb).support hm⟩
  have := card_le_card le
  rw [card_biUnion hd] at this
  exact (sum_le_sum loc).trans this

end JSP621.Score
