module
public import JSP621.TerminalCore
public import JSP621.IntactKeep

/-!
In the terminal substitution an occurrence using the new leaf triple
uses its two other points internally. Swapping the leaf with a missing
old label restores the original block and preserves its interior.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G S O : System α} {x y t u v w : α}
  {f l e : Finset α} {a b : Occ α}

theorem Terminal.tab_absent (d : Terminal H G f l x y t)
    (hs : S ⊆ insert {t,u,v} (G.erase e)) (ha : Valid O S a) : t ∉ a.2 := by
  have fresh : t ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have only : ∀ r ∈ S, t ∈ r → r = {t,u,v} :=
    fun r hr tr => (mem_insert.mp (hs hr)).resolve_right
      (fun h => fresh (mem_verts_of_mem (mem_of_mem_erase h) tr))
  have low : deg S t ≤ 1 := card_le_one.mpr fun _ hr _ hi =>
    (only _ (mem_filter.mp hr).1 (mem_filter.mp hr).2).trans
      (only _ (mem_filter.mp hi).1 (mem_filter.mp hi).2).symm
  exact fun h => (by have := ha.degree h; omega)

theorem Terminal.tab_points (d : Terminal H G f l x y t)
    (hs : S ⊆ insert {t,u,v} (G.erase e)) (ha : Valid O S a) (hm : {t,u,v} ∈ a.1) :
    u ∈ a.2 ∧ v ∈ a.2 ∧ t ∈ verts a.1 \ a.2 := by
  have nt := d.tab_absent hs ha
  have both := ha.two_inside hm
  have sub : ({t,u,v} : Finset α) ∩ a.2 ⊆ {u,v} := by
    intro z hz
    obtain ⟨zt,za⟩ := mem_inter.mp hz
    exact (mem_insert.mp zt).resolve_left (fun eq => nt (eq ▸ za))
  have eq := eq_of_subset_of_card_le sub ((card_insert_le u {v}).trans (by
    rw [card_singleton];exact both))
  have incl := eq.symm.subset.trans inter_subset_right
  exact ⟨incl (by simp),incl (by simp),mem_sdiff.mpr
    ⟨mem_verts_of_mem hm (mem_insert_self _ _),nt⟩⟩

theorem Terminal.tab_fresh (d : Terminal H G f l x y t) (h : InA H)
    (hs : S ⊆ insert {t,u,v} (G.erase e)) (ha : Valid O S a) (hb : Valid O S b)
    (full : score S b.1 b.2 = 2) (dis : Disjoint a.2 b.2) (hw : w ∈ b.2) :
    w ∉ verts a.1 := by
  have h3 : ∀ r ∈ S, r.card ≤ 3 := by
    intro r hr
    rcases mem_insert.mp (hs hr) with rfl|m
    · have := card_insert_le t {u,v}
      have h' := card_insert_le u {v}
      rw [card_singleton] at h'
      omega
    exact (h.1.card3 r (d.sub.2.2 (mem_of_mem_erase m))).le
  intro wa
  have endp : w ∈ verts a.1 \ a.2 := mem_sdiff.mpr ⟨wa,disjoint_right.mp dis hw⟩
  exact (mem_sdiff.mp (ha.end_away hb dis h3 full endp)).2 (mem_union_right _ hw)

/-- Relabel just the end, keeping all old edges of the block unchanged.
Freshness is relative to the block itself. -/
theorem Terminal.tab_restore_occ (d : Terminal H G f l x y t)
    (he : e ∈ G) (eq : e = {u,v,w}) (hs : S ⊆ insert {t,u,v} (G.erase e))
    (ha : Valid O S a) (hm : {t,u,v} ∈ a.1) (nw : w ∉ verts a.1) :
    ∃ R : System α, Valid H H (R,a.2) ∧ e ∈ R ∧ ∀ r ∈ G, r ∈ a.1 → r ∈ R := by
  let σ := Equiv.swap t w
  have nt : t ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have fix : ∀ r ∈ G, r ∈ a.1 → r.image σ = r := by
    intro r hr ra
    have eq' : ∀ z ∈ r, σ z = id z := fun _ hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => nt (mem_verts_of_mem hr (h ▸ hz)))
        (fun h => nw (mem_verts_of_mem ra (h ▸ hz)))
    exact (image_congr eq').trans image_id
  have tab : ({t,u,v} : Finset α).image σ = e := by
    have hu : u ∈ e := by rw [eq];simp
    have hv : v ∈ e := by rw [eq];simp
    have ut : u ≠ t := fun h => nt (mem_verts_of_mem he (h ▸ hu))
    have vt : v ≠ t := fun h => nt (mem_verts_of_mem he (h ▸ hv))
    have uw : u ≠ w := fun h => nw (mem_verts_of_mem hm (by rw [← h];simp))
    have vw : v ≠ w := fun h => nw (mem_verts_of_mem hm (by rw [← h];simp))
    rw [image_insert,image_insert,image_singleton]
    unfold σ
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ut uw,
      Equiv.swap_apply_of_ne_of_ne vt vw,eq,insert_comm w u,pair_comm w v]
  have sub : a.1.image (image σ) ⊆ H := by
    intro r hr
    obtain ⟨s,sa,rfl⟩ := mem_image.mp hr
    rcases mem_insert.mp (hs (ha.2.1 sa)) with rfl|m
    · exact tab.symm ▸ d.sub.2.2 he
    rw [fix s (mem_of_mem_erase m) sa]
    exact d.sub.2.2 (mem_of_mem_erase m)
  refine ⟨_,⟨sub,sub,?_⟩,mem_image.mpr ⟨_,hm,tab⟩,
    fun r hr ra => mem_image.mpr ⟨r,ra,fix r hr ra⟩⟩
  have nt' := d.tab_absent hs ha
  have support : a.2 ⊆ verts a.1 := Valid.support
    (show Valid O a.1 a from ⟨ha.1,Subset.refl _,ha.2.2⟩)
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  refine ⟨k,σ ∘ g,fun _ hi _ hj h => hg hi hj (σ.injective h),?_,?_⟩
  · change a.1.image (image σ) = _
    rw [hE]
    unfold edges
    rw [image_image]
    exact image_congr fun _ _ => image_image
  change a.2 = _
  rw [hI]
  unfold inside
  apply image_congr
  intro i hi
  have gi : g i ∈ a.2 := hI.symm ▸ mem_image_of_mem g hi
  exact (Equiv.swap_apply_of_ne_of_ne (b:=w)
    (show g i ≠ t from fun h => nt' (h ▸ gi)) (fun h => nw (support (h ▸ gi)))).symm

theorem Terminal.restore_tab (d : Terminal H G f l x y t) (_h : InA H) (rob : Robust H)
    (he : e ∈ G) (eq : e = {u,v,w}) (hs : S ⊆ insert {t,u,v} (G.erase e))
    (ha : Valid O S a) (hm : {t,u,v} ∈ a.1) (nw : w ∉ verts a.1)
    (full : ∀ b ∈ G.erase e, ¬ Disjoint b a.2 → b ∈ a.1)
    (hf : (f ∩ a.2).card ≤ 1) (hl : (l ∩ a.2).card ≤ 1) : False := by
  obtain ⟨R,valid,er,old⟩ := d.tab_restore_occ he eq hs ha hm nw
  have dis : Disjoint {t,x,y} a.2 := by
    apply disjoint_right.mpr
    intro z za
    have nz : z ≠ t := fun h => d.tab_absent hs ha (h ▸ za)
    have zv := verts_mono hs (ha.support za)
    rw [verts_insert] at zv
    have zg : z ∈ verts G := by
      rcases mem_union.mp zv with h|h
      · have := (mem_insert.mp h).resolve_left nz
        exact mem_verts_of_mem he (by rw [eq];simp only [mem_insert,mem_singleton] at this ⊢;tauto)
      exact verts_mono (erase_subset ..) h
    exact disjoint_left.mp d.data.fresh zg
  have sub : positions (H \ R) a.2 ⊆ positions {f} a.2 ∪ positions {l} a.2 := by
    intro p hp
    obtain ⟨hm,hz⟩ := mem_sigma.mp hp
    obtain ⟨ph,no⟩ := mem_sdiff.mp hm
    rw [d.shape,Leaf.swap,mem_insert,mem_insert,mem_insert] at ph
    rcases ph with tab|first|second|g
    · exact (disjoint_left.mp dis (tab ▸ (mem_inter.mp hz).1) (mem_inter.mp hz).2).elim
    · exact mem_union_left _ (mem_sigma.mpr ⟨mem_singleton.mpr first,hz⟩)
    · exact mem_union_right _ (mem_sigma.mpr ⟨mem_singleton.mpr second,hz⟩)
    exact (no (old _ g (full _ (mem_erase.mpr ⟨fun h => no (h.symm ▸ er),g⟩)
      (not_disjoint_iff_nonempty_inter.mpr ⟨p.2,hz⟩)))).elim
  have cnt := ((rob _ valid).trans (card_le_card sub)).trans (card_union_le _ _)
  simp only [positions,card_sigma,sum_singleton] at cnt
  omega

end JSP621.Score
