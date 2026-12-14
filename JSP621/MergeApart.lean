module
public import JSP621.MergeThree

/-!
The strict degree budget in the side itself proves disjointness without
a second count of the positions in the host. Both leaves disappear
when a common non-leaf is deleted. The cost is already 18.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {C H : System α} {x y t z : α} {e f : Finset α}

theorem shared_high (co : Connected C) (many : 2 ≤ C.card)
    (he : e ∈ C) (hf : f ∈ C) (meet : ¬ Disjoint e f) :
    ∃ z ∈ e, z ∈ f ∧ 2 ≤ deg C z := by
  have two : ∀ s ∈ C, s ≠ e → ∀ z ∈ e, z ∈ s → 2 ≤ deg C z := by
    intro s hs ns z ze zs
    by_contra! d
    exact ns (card_le_one.mp (show deg C z ≤ 1 from by omega)
      _ (mem_filter.mpr ⟨hs,zs⟩) _ (mem_filter.mpr ⟨he,ze⟩))
  by_cases ne : f = e
  · subst f
    have pos : (C.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he];omega)
    have hit := co.2 {e} (C.erase e) (singleton_nonempty _) pos (by simp) (by simp [he])
    rw [verts_singleton] at hit
    obtain ⟨z,hz⟩ := card_pos.mp hit
    obtain ⟨ze,hz⟩ := mem_inter.mp hz
    obtain ⟨s,hs,zs⟩ := in_verts_iff.mp hz
    exact ⟨z,ze,ze,two s (mem_of_mem_erase hs) (mem_erase.mp hs).1 z ze zs⟩
  obtain ⟨z,ze,zf⟩ := not_disjoint_iff.mp meet
  exact ⟨z,ze,zf,two _ hf ne z ze zf⟩

theorem leaf_apart (first : FirstQ H) (sub : C ⊆ H) (cr : Critical C)
    (co : Connected C) (many : 2 ≤ C.card) (pos : 1 ≤ value unitCost C) (bl : Blank C)
    (ne : x ≠ y) (dx : deg C x = 1) (dy : deg C y = 1)
    (he : e ∈ C) (xe : x ∈ e) (hf : f ∈ C) (yf : y ∈ f) : Disjoint e f := by
  by_contra meet
  obtain ⟨z,ze,zf,dz⟩ := shared_high co many he hf meet
  have zx : z ≠ x := by rintro rfl;omega
  have zy : z ≠ y := by rintro rfl;omega
  have nz : z ∉ ({x,y} : Finset α) := by simp [zx,zy]
  obtain ⟨P,hp⟩ := exists_maximizing C C
  have st : Step C C P := by
    refine ⟨first.cl.1.mono sub,co,cr,?_,hp⟩
    intro D s r d
    exact (ClassRestriction s.1).mpr ((ClassRestriction (s.1.trans sub)).mp
      (first.ih _ (lt_of_lt_of_le s sub) r d))
  have eq : del C {z,x,y} = del C {z} := by
    ext r
    simp only [del,mem_filter,disjoint_insert_right,disjoint_singleton_right]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    rintro ⟨hr,zr⟩
    exact ⟨hr,zr,fun xr => zr ((card_le_one.mp dx.le _
      (mem_filter.mpr ⟨he,xe⟩) _ (mem_filter.mpr ⟨hr,xr⟩)) ▸ ze),
      fun yr => zr ((card_le_one.mp dy.le _
      (mem_filter.mpr ⟨hf,yf⟩) _ (mem_filter.mpr ⟨hr,yr⟩)) ▸ zf)⟩
  have sx : ({z,x,y} : Finset α) ⊆ verts C :=
    insert_subset (mem_verts_of_mem he ze) (insert_subset (mem_verts_of_mem he xe)
      (singleton_subset_iff.mpr (mem_verts_of_mem hf yf)))
  have b := (st.delete sx (insert_nonempty _ _) (by
    rw [eq];exact tau_le_tau_del_add_one st.ha.edges_nonempty z)).1
  rw [card_insert_of_notMem nz,card_pair ne,sum_insert nz,sum_pair ne, gap,excess,bl _ hp.1] at b
  omega

theorem low_boundary (hc : C ∈ comps (del H {t}))
    (low : ∀ x ∈ terms H C t, deg H x = 2) : ∀ e ∈ H \ C, ∀ z ∈ e, deg C z ≤ 1 := by
  intro e he z ze
  by_contra! d
  have zv := mem_verts_of_deg_pos (show 0 < deg C z by omega)
  have hz : z ∈ terms H C t := by
    by_contra h
    exact (mem_sdiff.mp he).2 (mem_comp_of_nonterm hc (mem_sdiff.mp he).1 ze zv h)
  have sub : C ⊆ H.erase e := fun f hf => mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp he).2 (eq ▸ hf),comp_subset hc hf⟩
  have := E757.deg_mono sub z
  have := E757.deg_erase_add_one (mem_sdiff.mp he).1 ze
  have := low z hz
  omega

theorem side_impossible (first : FirstQ H) (blank : Blank H) (hc : C ∈ comps (del H {t}))
    (cr : Critical C) (many : 2 ≤ C.card) (pos : 1 ≤ value unitCost C)
    (bounds : ∀ z ∈ verts H, deg H z = 2 ∨ deg H z = 3)
    (act : ∀ z ∈ verts H, deg H z = 3 → NearLow H z → Cross H z)
    (card : (terms H C t).card = 3) (low : ∀ x ∈ terms H C t, deg H x = 2)
    (hi : ∀ x ∈ terms H C t, ∀ y ∈ terms H C t, x ≠ y → Incomp C x y) : False := by
  have co := component_connected (first.cl.1.mono (del_subset H {t})).edges_nonempty hc
  have b := low_boundary hc low
  have z := blank_of_leaf_boundary blank (comp_subset hc) b
  have leaf : ∀ x ∈ terms H C t, deg C x = 1 := by
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp (terms_subset_verts_sdiff hc hx)
    exact le_antisymm (b _ he _ xe) (one_le_deg (mem_inter.mp hx).1)
  have l : Three H C t := ⟨first.cl.1.1,bounds,act,hc,card,low,fun x hx y hy ne _ he xe _ hf yf =>
    leaf_apart first (comp_subset hc) cr co many pos z ne (leaf x hx) (leaf y hy) he xe hf yf⟩
  exact l.impossible first blank cr pos hi

end JSP621.Merge
