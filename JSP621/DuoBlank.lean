module
public import JSP621.DuoCritical

/-!
The leaf-edge table is the same finite block test as in LeafTransfer.
Here the exterior can have arbitrary minimum transversals. Only the
degrees of labels on the inserted edge enter the argument.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score Packing Block
variable {α : Type*} [DecidableEq α] {B C H : System α} {t x y l : α}
  {g : ℕ → α} {k : Fin 3}

set_option maxRecDepth 4096 in
private theorem tab_table : ∀ b : Fin 3, ∀ e ∈ base b, ∀ v ∈ e,
    2 ≤ degree b v ∨ ∃ u ∈ e, 3 ≤ degree b u := by decide +kernel

private theorem image_degree (hg : Set.InjOn g ↑(ends ∪ interior))
    (hs : edges k g ⊆ H) (v : ℕ) : degree k v ≤ deg H (g v) := by
  have hi := (labels_inj hg k).mono
    (coe_subset.mpr (filter_subset (fun e => v ∈ e) (base k)))
  unfold degree
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro e he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  obtain ⟨hb,hv⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hs (mem_image_of_mem _ hb),mem_image_of_mem _ hv⟩

theorem Tab.no_base (d : Tab H B C t x y l)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hs : edges k g ⊆ model H C l x y) :
    {l,x,y} ∉ edges k g := by
  intro h
  obtain ⟨e,he,heq⟩ := mem_image.mp h
  obtain ⟨v,hv,hvl⟩ := mem_image.mp (show l ∈ e.image g by rw [heq];simp)
  rcases tab_table k e he v hv with hi|⟨u,hu,hi⟩
  · have hh := hi.trans (image_degree hg hs v)
    rw [hvl] at hh
    have empty : (H \ C).filter (l ∈ ·) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => d.fresh
        (mem_verts_of_mem (mem_filter.mp h).1 (mem_filter.mp h).2)
    simp [deg,model,filter_insert,empty] at hh
  have hh := hi.trans (image_degree hg hs u)
  have gu : g u ∈ ({l,x,y} : Finset α) := by rw [← heq]; exact mem_image_of_mem _ hu
  have old := (d.old_low _).resolve_right (not_not.mpr (d.old gu))
  unfold deg model at hh
  rw [filter_insert,ite_eq_left gu] at hh
  exact (by have := hh.trans (card_insert_le _ _);unfold deg at old;omega)

theorem Tab.unscored (d : Tab H B C t x y l) : Blank (model H C l x y) := by
  have old : Blank (H \ C) := by
    apply blank_of_leaf_boundary d.blank sdiff_subset
    intro e he z ze
    have ec : e ∈ C := by
      by_contra no
      exact (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,no⟩)
    exact (d.old_low z).resolve_right (not_not.mpr (mem_verts_of_mem ec ze))
  intro Q hQ
  apply sum_eq_zero
  intro a ha
  obtain ⟨_,hs,k,g,hg,he,hi⟩ := hQ.1 a ha
  have sub : a.1 ⊆ H \ C := by
    rw [he] at hs ⊢
    intro e hm
    exact (mem_insert.mp (hs hm)).resolve_left fun eq => d.no_base hg hs (eq ▸ hm)
  have low := old.low (a := a) ⟨sub,sub,k,g,hg,he,hi⟩
  apply Nat.sub_eq_zero_of_le
  apply low.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,hz⟩ := mem_sigma.mp hp
  exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hp).1,
    (mem_sdiff.mp hp).2⟩,hz⟩

theorem Duo.impossible (d : Duo H B C t) : False := by
  obtain ⟨x,y,l,r⟩ := d.build
  have core := d.first.smaller _ r.closed r.counts.1 _ (Subset.refl _) r.critical r.connected
  obtain ⟨P,hp⟩ := exists_maximizing (model H C l x y) (model H C l x y)
  have := (core P hp).1
  rw [r.unscored P hp.1,r.counts.2] at this
  simp [excess] at this

theorem no_two_inc (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3)
    (a : Tip H t) (two : P3Two H (del H {t})) (hc : C ∈ comps (del H {t}))
    (cnt : (incidences H C).card = 2) : False := by
  obtain ⟨U,V,uv,parts,vu,vv,_⟩ := two
  rw [parts,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact Duo.impossible ⟨first,blank,eq,a,uv.symm,parts.trans (pair_comm ..),vu,cnt⟩
  exact Duo.impossible ⟨first,blank,eq,a,uv,parts,vv,cnt⟩

theorem no_two (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3)
    (a : Tip H t) (two : P3Two H (del H {t})) (hc : C ∈ comps (del H {t}))
    (cnt : (terms H C t).card = 2) : False :=
  no_two_inc first blank eq a two hc ((incidence_terms first.cl.1.1 hc).trans cnt)

end JSP621.Merge
