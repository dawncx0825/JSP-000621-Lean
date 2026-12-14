module
public import JSP621.ArmsPair

/-! Nine-point obstruction to ordinary insertion after deleting both ends.
Here minimality in the entire ordinary class is required. -/

@[expose] public section
namespace JSP621
open E757 PA757 Finset Block
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
    {g : ℕ → α} {f l : Finset α} {i j : ℕ}

theorem LeastQ.no_whole_insertion (h : LeastQ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) {T : Finset α}
    (ext : T ⊆ verts H \ whole g)
    (un : ∀ x ∈ T, ¬ Available (del H (whole g)) x) :
    ¬ ClassQ (insert T (del H (whole g))) := by
  intro ok
  obtain ⟨hi,hi9,_⟩ := whole_facts hg hb
  have hd := weak_whole_drop h.1.1 h.2.1 h.mini hg hb hcard
  have sub := del_subset H (whole g)
  have hv : verts (insert T (del H (whole g))) ⊆ verts H \ whole g := by
    rw [verts_insert]
    exact union_subset ext (fun x hx => mem_sdiff.mpr
      ⟨verts_mono sub hx,disjoint_left.mp (disjoint_verts_del H (whole g)) hx⟩)
  have vn := card_le_card hv
  rw [card_sdiff_of_subset hi] at vn
  have hn := card_le_card hi
  have hm := (card_insert_le T (del H (whole g))).trans (Nat.add_le_add_right (card_le_card sub) 1)
  have le := h.2.2 _ ok (by unfold size; omega)
  obtain ⟨S,hs,_⟩ := exists_tauSet ok.1.edges_nonempty
  have htr : IsTransversal (del H (whole g)) S := fun e he => hs.1 e (mem_insert_of_mem he)
  have ht := tau_le_card htr
  have he := hs.2
  have bad := h.2.1
  obtain ⟨x,hx⟩ := hs.1 T (mem_insert_self _ _)
  exact un x (mem_inter.mp hx).1 ⟨S,⟨htr,by omega⟩,(mem_inter.mp hx).2⟩

/-- When both contacts are universal the exterior contains a pool of at
least three unavailable points. No triple in the pool can be inserted in Q,
even after removing the original two ends. -/
theorem LeastQ.universal_pool (h : LeastQ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) (a : TwoArms H k g f l i j)
    (hi : i ∈ universal k) (hj : j ∈ universal k) :
    let U := (f \ inside g) ∪ (l \ inside g)
    3 ≤ U.card ∧ U ⊆ verts H \ whole g ∧
    (∀ x ∈ U, ¬ Available (del H (whole g)) x) ∧
    ∀ T ∈ U.powersetCard 3, ¬ ClassQ (insert T (del H (whole g))) := by
  intro U
  obtain ⟨_,hl,ul⟩ := a.far h.1.1 h.2.1 h.mini hg hb hcard hi
  obtain ⟨_,hf,uf⟩ := a.flip.far h.1.1 h.2.1 h.mini hg hb hcard hj
  have hs : U ⊆ verts H \ whole g := union_subset hf hl
  have un : ∀ x ∈ U, ¬ Available (del H (whole g)) x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact uf x (mem_sdiff.mp hx).1
    exact ul x (mem_sdiff.mp hx).1
  refine ⟨?_,hs,un,?_⟩
  · have hf' : f ∈ externalEdges H k g := by rw [a.arms]; simp
    have hl' : l ∈ externalEdges H k g := by rw [a.arms]; simp
    have hn := h.1.1.1.linear f (mem_sdiff.mp (mem_filter.mp hf').1).1
      l (mem_sdiff.mp (mem_filter.mp hl').1).1 a.distinct
    have hs' : ((f \ inside g) ∩ (l \ inside g)).card ≤ 1 :=
      (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans hn
    have hcf := (a.off_pair h.1.1).1
    have hcl := (a.flip.off_pair h.1.1).1
    have hc := card_union_add_card_inter (f \ inside g) (l \ inside g)
    unfold U
    omega
  · intro T ht
    have hx := (mem_powersetCard.mp ht).1
    exact h.no_whole_insertion hg hb hcard (hx.trans hs) (fun x hm => un x (hx hm))
end JSP621
