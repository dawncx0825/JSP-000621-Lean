module
public import JSP621.Realized
public import JSP621.Critical

/-! The two realizations in (13.1) each have two edges meeting
both pairs, and two edges meeting every edge. In particular the
remaining edges stay together after any single deletion. -/
@[expose] public section
namespace JSP621.Exterior.Realized
open E757 PA757 Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {W K C : Family α}
  {X Y e f : Finset α} {x : α}

def Crosses (X Y e : Finset α) := (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty

private def two (W : Family α) (p : Finset α → Prop) :=
  ∃ e ∈ W, ∃ f ∈ W, e ≠ f ∧ p e ∧ p f

private theorem table :
    (∃ e ∈ FRows, ∃ f ∈ FRows, e ≠ f ∧
      (e ∩ {0,1}).Nonempty ∧ (e ∩ {2,3}).Nonempty ∧ (f ∩ {0,1}).Nonempty ∧ (f ∩ {2,3}).Nonempty) ∧
    (∃ e ∈ QRows, ∃ f ∈ QRows, e ≠ f ∧
      (e ∩ {0,1}).Nonempty ∧ (e ∩ {2,3}).Nonempty ∧ (f ∩ {0,1}).Nonempty ∧ (f ∩ {2,3}).Nonempty) ∧
    (∃ e ∈ FRows, ∃ f ∈ FRows, e ≠ f ∧
      (∀ u ∈ FRows, (u ∩ e).Nonempty) ∧ (∀ u ∈ FRows, (u ∩ f).Nonempty)) ∧
    ∃ e ∈ QRows, ∃ f ∈ QRows, e ≠ f ∧
      (∀ u ∈ QRows, (u ∩ e).Nonempty) ∧ (∀ u ∈ QRows, (u ∩ f).Nonempty) := by
  refine ⟨⟨{0,2,4}, by decide, {0,3,5}, by decide, by decide +kernel⟩,
    ⟨{2,1,4}, by decide, {0,6,3}, by decide, by decide +kernel⟩,
    ⟨{0,2,4}, by decide, {0,3,5}, by decide, by decide +kernel⟩,
    ⟨{0,4,5}, by decide, {2,5,6}, by decide, by decide +kernel⟩⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem mapped (l : α ↪ β) {p : Finset α → Prop} {q : Finset β → Prop}
    (h : two W p) (imp : ∀ e, p e → q (e.map l)) : two (W.map (rowEmbedding l)) q := by
  obtain ⟨e,he,f,hf,ne,pe,pf⟩ := h
  exact ⟨_,mem_map_of_mem _ he,_,mem_map_of_mem _ hf,(rowEmbedding l).injective.ne ne,
    imp _ pe,imp _ pf⟩

private theorem map_cross (l : α ↪ β)
    (h : ∃ e ∈ W, ∃ f ∈ W, e ≠ f ∧ (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty ∧
      (f ∩ X).Nonempty ∧ (f ∩ Y).Nonempty) :
    two (W.map (rowEmbedding l)) (Crosses (X.map l) (Y.map l)) := by
  obtain ⟨e,he,f,hf,ne,a,b,c,d⟩ := h
  apply mapped l (p:=Crosses X Y) ⟨e,he,f,hf,ne,⟨a,b⟩,c,d⟩
  simp only [Crosses,← map_inter,map_nonempty,imp_self,implies_true]

private theorem map_center (l : α ↪ β)
    (h : two W (fun e => ∀ u ∈ W, (u ∩ e).Nonempty)) :
    two (W.map (rowEmbedding l)) (fun e => ∀ u ∈ W.map (rowEmbedding l), (u ∩ e).Nonempty) := by
  apply mapped l h
  intro e hu u hm
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hm
  change (v.map l ∩ e.map l).Nonempty
  rw [← map_inter,map_nonempty]
  exact hu _ hv

theorem bridges (d : Realized W X Y) :
    ∃ e ∈ W, ∃ f ∈ W, e ≠ f ∧ Crosses X Y e ∧ Crosses X Y f := by
  have swap : ∀ {Z : Family α} {P Q : Finset α}, two Z (Crosses P Q) → two Z (Crosses Q P) := by
    rintro _ _ _ ⟨e,he,f,hf,ne,⟨a,b⟩,c,d⟩
    exact ⟨e,he,f,hf,ne,⟨b,a⟩,d,c⟩
  change two W (Crosses X Y)
  rcases d with ⟨l,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨l,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simpa only [map_insert,map_singleton] using map_cross l table.1
  · simpa only [map_insert,map_singleton] using swap (map_cross l table.1)
  · simpa only [map_insert,map_singleton] using map_cross l table.2.1
  simpa only [map_insert,map_singleton] using swap (map_cross l table.2.1)

private theorem one_left {p : Finset α → Prop} (t : two W p) (sm : (W \ K).card ≤ 1) :
    ∃ e ∈ W ∩ K, p e := by
  obtain ⟨e,he,f,hf,ne,pe,pf⟩ := t
  by_cases ek : e ∈ K
  · exact ⟨e,mem_inter.mpr ⟨he,ek⟩,pe⟩
  have fk : f ∈ K := by
    by_contra no
    exact ne (card_le_one.mp sm _ (mem_sdiff.mpr ⟨he,ek⟩) _ (mem_sdiff.mpr ⟨hf,no⟩))
  exact ⟨f,mem_inter.mpr ⟨hf,fk⟩,pf⟩

theorem bridge (d : Realized W X Y) (sm : (W \ K).card ≤ 1) :
    ∃ e ∈ W ∩ K, Crosses X Y e := one_left d.bridges sm

theorem closed (d : Realized W X Y) (sm : (W \ K).card ≤ 1)
    (hc : IsClosedIn K C) (xw : x ∈ verts (W ∩ K)) (xc : x ∈ verts C) : W ∩ K ⊆ C := by
  have center : two W (fun e => ∀ u ∈ W, (u ∩ e).Nonempty) := by
    rcases d with ⟨l,rfl,_⟩|⟨l,rfl,_⟩
    · exact map_center l table.2.2.1
    exact map_center l table.2.2.2
  obtain ⟨e,he,join⟩ := one_left center sm
  obtain ⟨f,hf,xf⟩ := mem_biUnion.mp xw
  obtain ⟨fw,fk⟩ := mem_inter.mp hf
  have fc := hc.2 _ fk (not_disjoint_iff.mpr ⟨x,xf,xc⟩)
  obtain ⟨y,hy⟩ := join _ fw
  have ec := hc.2 _ (mem_inter.mp he).2 (not_disjoint_iff.mpr
    ⟨y,(mem_inter.mp hy).2,mem_biUnion.mpr ⟨_,fc,(mem_inter.mp hy).1⟩⟩)
  intro u hu
  obtain ⟨z,hz⟩ := join _ (mem_inter.mp hu).1
  exact hc.2 _ (mem_inter.mp hu).2 (not_disjoint_iff.mpr
    ⟨z,(mem_inter.mp hz).1,mem_biUnion.mpr ⟨_,ec,(mem_inter.mp hz).2⟩⟩)

end JSP621.Exterior.Realized
