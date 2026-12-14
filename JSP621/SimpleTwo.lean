module
public import JSP621.SimpleEnds

/-! A single simple demand uses at least two additional positions.
The two savings in the exterior would otherwise splice to a minimum
meeting both ends and the extra edge, impossible for a defective block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H C : System α}
  {P A : Finset (Occ α)} {p : Occ α → α} {a : Occ α}
  {T W f e : Finset α} {u h : α}

namespace Simple

theorem projection (H : System α) (W : Finset α) :
    (verts H ∩ W).card ≤ (positions H W).card := by
  have sub : verts H ∩ W ⊆ (positions H W).image Sigma.snd := by
    intro x hx
    obtain ⟨xv,xw⟩ := mem_inter.mp hx
    obtain ⟨i,hi,xi⟩ := in_verts_iff.mp xv
    exact mem_image.mpr ⟨⟨i,x⟩,mem_sigma.mpr ⟨hi,mem_inter.mpr ⟨xi,xw⟩⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem mark_eq (d : Pointing H A p f a u h e) (s : Trial H P A p)
    (ht : T = marker A f h) (len : T.card = 3) : T = insert h (f.erase u) := by
  have um : u ∈ mid A := mem_biUnion.mpr ⟨a,d.own,d.defc.inside⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [ht] at hx
    obtain ⟨xf,xm⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp xf with rfl|xf
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => xm (eq.symm ▸ um),xf⟩)
  refine (card_insert_le _ _).trans ?_
  rw [card_erase_of_mem d.defc.hit,s.st.ha.1.card3 _ (mem_sdiff.mp d.defc.extra).1,len]

end Simple

open Simple in
theorem simple_two (d : Pointing H A p f a u h e) (s : Trial H P A p)
    (ht : T = marker A f h) (len : T.card = 3) (cg : C ⊆ outer H A)
    (cr : Critical (insert T C)) (nt : T ∉ C) :
    2 ≤ (positions (H \ C) (verts (insert T C))).card - T.card := by
  let G := del H a.2
  let W := verts (insert T C)
  let B := verts a.1 \ a.2
  have co : C ⊆ G := fun _ hi => mem_filter.mpr
    ⟨(mem_filter.mp (cg hi)).1,(mem_filter.mp (cg hi)).2.mono_right
      (fun _ hx => mem_biUnion.mpr ⟨a,d.own,hx⟩)⟩
  have gh : G ⊆ H := del_subset _ _
  have hn := s.st.ha.edges_nonempty
  have cn : ∀ i ∈ C, i.Nonempty := fun _ hi => hn _ (gh (co hi))
  have ts : T ⊆ W := fun _ hx => mem_verts_of_mem (mem_insert_self _ _) hx
  have cs : verts C ⊆ W := verts_mono (subset_insert _ _)
  have hh : h ∈ B := d.atEnd
  obtain ⟨l,hl⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ ({h} : Finset α) from fun sub => by
    have := card_le_card sub
    rw [card_singleton] at this
    have : B.card = 2 := d.defc.valid.end_count
    omega)
  obtain ⟨hl,lh⟩ := mem_sdiff.mp hl
  have ne := (show l ≠ h from fun eq => lh (mem_singleton.mpr eq)).symm
  have ends : B = {h,l} := by
    exact (eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr hl))
      (by rw [card_pair ne];exact d.defc.valid.end_count.le)).symm
  obtain ⟨V,hv,all⟩ := d.defc.saved s.st.cr hn
  obtain ⟨U,hu,hu',hit⟩ := retained d.defc s.st.cr hn hh hl ne
  have eq := mark_eq d s ht len
  have ht' : h ∈ T := eq.symm ▸ mem_insert_self _ _
  have tsub : T ⊆ verts (H \ G) ∩ W := by
    refine subset_inter ?_ ts
    rw [eq]
    have rem : f ∈ H \ G := mem_sdiff.mpr ⟨(mem_sdiff.mp d.defc.extra).1,
      fun hf => disjoint_left.mp (mem_filter.mp hf).2 d.defc.hit d.defc.inside⟩
    exact insert_subset (verts_mono (removed d.defc) (mem_sdiff.mp hh).1)
      (fun _ hx => mem_verts_of_mem rem (mem_of_mem_erase hx))
  by_contra! small
  change (positions (H \ C) W).card - T.card < 2 at small
  rw [positions_add gh co] at small
  have cost := (card_le_card tsub).trans (projection (H \ G) W)
  have lower := projection (G \ C) W
  have one : (verts (G \ C) ∩ W).card ≤ 1 := by omega
  have hitU : (T ∩ U).Nonempty := ⟨h,mem_inter.mpr ⟨ht',hu'⟩⟩
  have hitV : (T ∩ V).Nonempty := ⟨h,mem_inter.mpr ⟨ht',all hh⟩⟩
  have contact := (cut co cn cr nt ts cs one hv hitV).2.1
  have exactT := eq_of_subset_of_card_le tsub (show (verts (H \ G) ∩ W).card ≤ T.card from by
    have := projection (H \ G) W
    omega)
  have out : l ∉ W := by
    intro lw
    have lt : l ∈ T := exactT.symm ▸ mem_inter.mpr
      ⟨verts_mono (removed d.defc) (mem_sdiff.mp hl).1,lw⟩
    rw [eq] at lt
    exact disjoint_left.mp (miss d.defc s.st.cr hn hv all)
      (mem_of_mem_erase ((mem_insert.mp lt).resolve_left ne.symm)) (all hl)
  have minimum := splice co cn cr nt ts cs one hu hitU hv hitV
  have keep : B ⊆ (V \ W) ∪ (U ∩ W) := by
    rw [ends]
    exact insert_subset (mem_union_right _ (mem_inter.mpr ⟨hu',ts ht'⟩))
      (singleton_subset_iff.mpr (mem_union_left _ (mem_sdiff.mpr ⟨all hl,out⟩)))
  obtain ⟨x,hx⟩ := hit
  obtain ⟨xf,xu⟩ := mem_inter.mp hx
  exact disjoint_left.mp (miss d.defc s.st.cr hn minimum keep) (mem_of_mem_erase xf)
    (mem_union_right _ (mem_inter.mpr ⟨xu,ts (eq.symm ▸ mem_insert_of_mem xf)⟩))

end JSP621.Score
