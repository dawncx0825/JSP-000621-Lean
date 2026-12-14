module
public import JSP621.MergeClass
public import JSP621.P3Delete

/-!
Splitting geometry on the host before identification. The condition is
formulated directly in terms of the components after deleting a point.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {C H A B : System α} {z w u v : α} {e : Finset α}

/-- Each link has exactly one endpoint in each component. -/
def Cross (H : System α) (z : α) : Prop :=
  ∀ A ∈ comps (del H {z}), ∀ e ∈ H, z ∈ e → (e ∩ verts A).card = 1

theorem Cross.no_path (h : Cross H z) (he : e ∈ H) (hz : z ∈ e)
    (hu : u ∈ e) (hv : v ∈ e) (ne : u ≠ v)
    {r : Finset α} (hr : r ∈ H) (hzr : z ∉ r) (hur : u ∈ r)
    {s : Finset α} (hs : s ∈ H) (hzs : z ∉ s) (hvs : v ∈ s) :
    Disjoint r s := by
  have ur := mem_verts_of_mem (mem_del_of_not_mem hr hzr) hur
  have hc := mem_comps.mpr ⟨u,ur,rfl⟩
  have ha := mem_verts_compOf ur
  have cl := (isClosedIn_of_mem_comps hc).2
  apply disjoint_left.mpr
  intro t tr ts
  have rA := cl r (mem_del_of_not_mem hr hzr) (not_disjoint_iff.mpr ⟨u,hur,ha⟩)
  have sA := cl s (mem_del_of_not_mem hs hzs)
    (not_disjoint_iff.mpr ⟨t,ts,mem_verts_of_mem rA tr⟩)
  exact ne (card_le_one.mp (h _ hc e he hz).le u (mem_inter.mpr ⟨hu,ha⟩) v
    (mem_inter.mpr ⟨hv,mem_verts_of_mem sA hvs⟩))

theorem connected_subset (co : Connected B) (cl : IsClosedIn H A) (sub : B ⊆ H)
    (ha : u ∈ verts A) (hb : u ∈ verts B) : B ⊆ A := by
  obtain ⟨f,hf,uf⟩ := in_verts_iff.mp hb
  have fa := cl.2 _ (sub hf) (not_disjoint_iff.mpr ⟨u,uf,ha⟩)
  intro e he
  by_contra h
  have hh := co.2 (B ∩ A) (B \ A) ⟨f,mem_inter.mpr ⟨hf,fa⟩⟩
    ⟨e,mem_sdiff.mpr ⟨he,h⟩⟩ (by simp [disjoint_left]; tauto)
    (by ext; simp)
  obtain ⟨x,hx⟩ := card_pos.mp hh
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  obtain ⟨r,hr,xr⟩ := in_verts_iff.mp xb
  exact (mem_sdiff.mp hr).2 (cl.2 _ (sub (mem_sdiff.mp hr).1)
    (not_disjoint_iff.mpr ⟨x,xr,verts_mono inter_subset_right xa⟩))

theorem other_edge (d : 2 ≤ deg H w) (e : Finset α) : ∃ f ∈ H, w ∈ f ∧ f ≠ e := by
  by_contra! he
  exact (Nat.not_succ_le_self 1) (d.trans (card_le_one.mpr fun f hf g hg =>
    (he _ (mem_filter.mp hf).1 (mem_filter.mp hf).2).trans
      (he _ (mem_filter.mp hg).1 (mem_filter.mp hg).2).symm))

theorem absent_other (hl : IsL3 H) (he : e ∈ H) (hz : z ∈ e) (hw : w ∈ e)
    (ne : w ≠ z) {f : Finset α} (hf : f ∈ H) (wf : w ∈ f) (fe : f ≠ e) :
    z ∉ f := fun zf => ne (card_le_one.mp (hl.linear f hf e he fe)
      w (mem_inter.mpr ⟨wf,hw⟩) z (mem_inter.mpr ⟨zf,hz⟩))

theorem two_others (h3 : e.card = 3) (hw : w ∈ e) :
    ∃ u ∈ e, u ≠ w ∧ ∃ v ∈ e, v ≠ w ∧ u ≠ v := by
  have hc : (e.erase w).card = 2 := by rw [card_erase_of_mem hw,h3]
  obtain ⟨u,v,n,eq⟩ := card_eq_two.mp hc
  have hu := mem_erase.mp (show u ∈ e.erase w by simp [eq])
  have hv := mem_erase.mp (show v ∈ e.erase w by simp [eq])
  exact ⟨u,hu.2,hu.1,v,hv.2,hv.1,n⟩

/-- Two splitting points cannot lie on one triple. -/
theorem Cross.far (h : Cross H z) (k : Cross H w) (hl : IsL3 H)
    (lo : ∀ t ∈ verts H, 2 ≤ deg H t) (ne : z ≠ w)
    (he : e ∈ H) (hz : z ∈ e) (hw : w ∈ e) : False := by
  have ex : ∃ c ∈ e, c ≠ z ∧ c ≠ w := by
    obtain ⟨u,hu,nu,v,hv,nv,n⟩ := two_others (hl.card3 e he) hz
    by_cases eq : u = w
    · exact ⟨v,hv,nv,eq ▸ n.symm⟩
    exact ⟨u,hu,nu,eq⟩
  obtain ⟨c,hc,cz,cw⟩ := ex
  obtain ⟨g,hg,cg,ge⟩ := other_edge (lo c (mem_verts_of_mem he hc)) e
  have ca := mem_verts_of_mem (mem_del_of_not_mem hg (absent_other hl he hz hc cz hg cg ge)) cg
  have cb := mem_verts_of_mem (mem_del_of_not_mem hg (absent_other hl he hw hc cw hg cg ge)) cg
  let A := compOf (del H {z}) c
  let B := compOf (del H {w}) c
  have a : A ∈ comps (del H {z}) := mem_comps.mpr ⟨c,ca,rfl⟩
  have b : B ∈ comps (del H {w}) := mem_comps.mpr ⟨c,cb,rfl⟩
  have zB : z ∉ verts B := fun zb => cz (card_le_one.mp (k _ b _ he hw).le
    _ (mem_inter.mpr ⟨hc,mem_verts_compOf cb⟩) _ (mem_inter.mpr ⟨hz,zb⟩))
  have wA : w ∉ verts A := fun wa => cw (card_le_one.mp (h _ a _ he hz).le
    _ (mem_inter.mpr ⟨hc,mem_verts_compOf ca⟩) _ (mem_inter.mpr ⟨hw,wa⟩))
  have s : B ⊆ del H {z} := fun _ hr =>
    mem_del_of_not_mem (comp_subset b hr) (fun zr => zB (mem_verts_of_mem hr zr))
  have co := component_connected (fun r hr =>
    card_pos.mp (by rw [hl.card3 _ (mem_filter.mp hr).1]; decide)) b
  have ba : B ⊆ A := connected_subset co (isClosedIn_of_mem_comps a) s
    (mem_verts_compOf ca) (mem_verts_compOf cb)
  obtain ⟨f,hf,wf,fe⟩ := other_edge (lo w (mem_verts_of_mem he hw)) e
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (f ∩ verts B).card by rw [k _ b _ hf wf];decide)
  exact wA (mem_verts_of_mem ((isClosedIn_of_mem_comps a).2 _
    (mem_del_of_not_mem hf (absent_other hl he hz hw ne.symm hf wf fe))
    (not_disjoint_iff.mpr ⟨t,(mem_inter.mp ht).1,verts_mono ba (mem_inter.mp ht).2⟩)) wf)

end JSP621.Merge
