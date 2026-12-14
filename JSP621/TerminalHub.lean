module
public import JSP621.TerminalEssential
public import JSP621.Duo

/-!
The center exception in cubic deletion. If the rows of F separate,
each side contains its three terminals as one whole edge. No two of
them belong to the same minimum transversal on that side.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Merge
variable {α : Type*} [DecidableEq α] {H N B C : System α} {v x y : α} {e : Finset α}

structure HubSplit (N : System α) (v : α) : Prop where
  hl : IsL3 N
  hub : FHubs N v
  dv : deg N v = 3
  co : Connected N
  cr : Critical N
  ok : ClassQ (del N {v})
  ck : Critical (del N {v})
  cross : Cross N v
  parts : ∃ B C, B ≠ C ∧ comps (del N {v}) = {B,C}

namespace HubSplit

theorem row (h : HubSplit N v) (hc : C ∈ comps (del N {v})) : terms N C v ∈ C := by
  have card := (h.cross.card_terms h.hl hc).trans h.dv
  have inrow : ∀ r ∈ N, v ∉ r → (∀ z ∈ r, z ∈ nbrs N v) →
      ∀ z ∈ r, z ∈ verts C → terms N C v ∈ C := by
    intro r hr vn all z zr zc
    have rc := (comp_or_x hc hr (not_disjoint_iff.mpr ⟨z,zr,zc⟩)).resolve_right vn
    have eq : r = terms N C v := eq_of_subset_of_card_le
      (fun _ hz => mem_inter.mpr ⟨mem_verts_of_mem rc hz,all _ hz⟩)
      (by rw [h.hl.card3 _ hr,card])
    exact eq ▸ rc
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (terms N C v).card by omega)
  obtain ⟨zc,zn⟩ := mem_inter.mp hz
  obtain ⟨g,hg,rfl,h0,h1,h2,h3,h4⟩ := h.hub
  have star := star3_of_edges h.dv h0 h1 h2
    (fun eq => by
      have h : g 1 ∈ ({g 0,g 3,g 4} : Finset α) := eq ▸ (by simp : g 1 ∈ ({g 0,g 1,g 2} : Finset α))
      simp [hg.eq_iff] at h)
    (fun eq => by
      have h : g 1 ∈ ({g 0,g 5,g 6} : Finset α) := eq ▸ (by simp : g 1 ∈ ({g 0,g 1,g 2} : Finset α))
      simp [hg.eq_iff] at h)
    (fun eq => by
      have h : g 3 ∈ ({g 0,g 5,g 6} : Finset α) := eq ▸ (by simp : g 3 ∈ ({g 0,g 3,g 4} : Finset α))
      simp [hg.eq_iff] at h)
  have all := nbrs_eq_of_star3 h.hl star
  have A := inrow _ h3 (by simp [hg.eq_iff]) (by rw [all]; intro u; simp;tauto) z
  have D := inrow _ h4 (by simp [hg.eq_iff]) (by rw [all]; intro u; simp;tauto) z
  rw [all] at zn
  simp only [mem_insert,mem_singleton] at A D zn
  tauto

theorem pair (h : HubSplit N v) (hc : C ∈ comps (del N {v})) (hx : x ∈ terms N C v)
    (hy : y ∈ terms N C v) (ne : x ≠ y) : Incomp C x y := by
  have ex : ∃ B, B ≠ C ∧ comps (del N {v}) = {B,C} := by
    obtain ⟨A,B,ab,p⟩ := h.parts
    rw [p,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact ⟨B,ab.symm,p.trans (pair_comm ..)⟩
    exact ⟨A,ab,p⟩
  obtain ⟨B,bc,parts⟩ := ex
  have hb : B ∈ comps (del N {v}) := by simp [parts]
  obtain ⟨_,e,he,ve,xe⟩ := mem_nbrs.mp (mem_inter.mp hx).2
  obtain ⟨_,f,hf,vf,yf⟩ := mem_nbrs.mp (mem_inter.mp hy).2
  have ef : e ≠ f := by
    rintro rfl
    exact ne (card_le_one.mp (h.cross _ hc _ he ve).le
      _ (mem_inter.mpr ⟨xe,(mem_inter.mp hx).1⟩) _ (mem_inter.mpr ⟨yf,(mem_inter.mp hy).1⟩))
  obtain ⟨r,s,hg,ge,gf⟩ := exists_third_edge h.hl h.dv he hf ve vf
  let g : Finset α := {v,r,s}
  have vg : v ∈ g := by simp [g]
  have eq3 : ({g,e,f} : System α) = N.filter (v ∈ ·) := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hg,vg⟩)
      (insert_subset (mem_filter.mpr ⟨he,ve⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,vf⟩)))) ?_
    rw [card_insert_of_notMem (by simp [g,ge,gf]),card_pair ef]
    exact h.dv.le
  have kn := h.ok.1.edges_nonempty
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (g ∩ verts B).card by rw [h.cross _ hb _ hg vg];decide)
  obtain ⟨U,hU,zu⟩ := (h.ck.component kn hb).available
    (h.ok.1.mono (isClosedIn_of_mem_comps hb).1).edges_nonempty (mem_inter.mp hz).2
  intro T hT taken
  have full := biUnion_comps kn
  rw [parts,biUnion_insert,singleton_biUnion,id_eq,id_eq] at full
  have tr : IsTransversal N (U ∪ T) := by
    intro k hk
    by_cases vk : v ∈ k
    · have km : k ∈ ({g,e,f} : System α) := by rw [eq3];exact mem_filter.mpr ⟨hk,vk⟩
      rw [mem_insert,mem_insert,mem_singleton] at km
      rcases km with rfl|rfl|rfl
      · exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_left _ zu⟩⟩
      · exact ⟨x,mem_inter.mpr ⟨xe,mem_union_right _ taken.1⟩⟩
      exact ⟨y,mem_inter.mpr ⟨yf,mem_union_right _ taken.2⟩⟩
    have km := mem_del_of_not_mem hk vk
    rw [← full,mem_union] at km
    exact km.elim (isTransversal_mono subset_union_left hU.1 k)
      (isTransversal_mono subset_union_right hT.1 k)
  have below := h.cr.strict_drop (fun r hr => card_pos.mp (by rw [h.hl.card3 _ hr];decide))
    (del_strict (mem_verts_of_mem he ve))
  rw [tau_eq_sum_comps kn,parts,sum_pair bc] at below
  have up := (tau_le_card tr).trans (card_union_le _ _)
  rw [hU.2,hT.2] at up
  omega

theorem leaf (h : HubSplit N v) (hc : C ∈ comps (del N {v})) (he : e ∈ N)
    (ve : v ∈ e) (off : ∀ z ∈ e, z ≠ v → deg N z = 2) : LeafHit N C := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (e ∩ verts C).card by rw [h.cross _ hc _ he ve];decide)
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  have nc := fun h => x_not_mem_of_mem_comp hc h ve
  refine ⟨⟨e,z⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,nc⟩,mem_inter.mpr ⟨ze,zc⟩⟩,?_⟩
  change deg C z = 1
  have sub : C ⊆ N.erase e := fun _ hr =>
    mem_erase.mpr ⟨fun eq => nc (eq ▸ hr),comp_subset hc hr⟩
  have := E757.deg_mono sub z
  have := E757.deg_erase_add_one he ze
  have := one_le_deg zc
  have := off _ ze (fun eq => x_not_mem_verts_comp hc (eq ▸ zc))
  omega

end HubSplit
end JSP621.Score
