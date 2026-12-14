module
public import JSP621.MixWitness
public import JSP621.MixDrop

/-! Choice of the two ends and the new edge for the mixed case. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)} {f : Finset α}

theorem MixedEnds.prelude (m : MixedEnds H K a b f P Q D) :
    ∃ x w u, x ∈ verts b.1 \ b.2 ∧ w ∈ verts b.1 \ b.2 ∧ x ≠ w ∧ Defect H H a f u ∧
      w ∉ f ∧ verts b.1 \ b.2 = {x,w} ∧ x ∉ f ∧
      tau H ≤ tau (insert (insert w (f.erase u)) (del (del K b.2) {x})) + 6 ∧
      Available (del K b.2) x ∧ (∀ S, IsTauSet (del K b.2) S → x ∈ S → Disjoint f S) := by
  have vb := m.h.chosen.1.1 _ m.hb
  have vB := vb.mono m.h.cut.strict.1
  have st := m.h.st.restrict_step m.h.cut.strict m.h.cr m.h.cut.co m.h.chosen
  have hn := st.ha.edges_nonempty
  obtain ⟨j,u,d⟩ := m.h.valid.defect m.defective
  have eq : j = f := by
    have hj : j ∈ H \ K := mem_sdiff.mpr ⟨(mem_sdiff.mp d.extra).1,
      fun h => disjoint_left.mp (mem_filter.mp (m.h.sub h)).2 d.hit d.inside⟩
    rw [m.split] at hj
    exact (mem_insert.mp hj).resolve_right (mem_sdiff.mp d.extra).2
  subst j
  obtain ⟨x,hx,xf,avoid,_⟩ := m.avoid
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((verts b.1 \ b.2).erase x).card by
    rw [card_erase_of_mem hx,vB.end_count];decide)
  obtain ⟨ne,hw⟩ := mem_erase.mp hw
  have pair : verts b.1 \ b.2 = {x,w} :=
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hw))
      (by rw [vB.end_count,card_pair ne.symm])).symm
  have wf : w ∉ f := by
    intro h
    obtain ⟨c,hc,nc,sc,wc⟩ := m.covered w (mem_inter.mpr
      ⟨h,verts_mono vb.2.1 (mem_sdiff.mp hw).1⟩)
    obtain ⟨_,_,dc⟩ := (st.hp.1.1 _ hc).defect sc
    have dis := st.hp.1.2 m.hb hc nc.symm
    exact disjoint_left.mp (st.mix_outside m.h.eqK.ge (st.hp.1.1 _ m.hb) dis m.full dc) hw wc
  refine ⟨x,w,u,hx,hw,ne.symm,d,wf,pair,xf,?_,m.end_available hx,avoid⟩
  let G := del K b.2
  let T := insert w (f.erase u)
  let L := insert T (del G {x})
  have hne : ∀ e ∈ L, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|h
    · exact insert_nonempty _ _
    exact hn _ (del_subset _ _ (del_subset _ _ h))
  obtain ⟨R,hR,_⟩ := exists_tauSet hne
  have hit : IsTransversal G (insert x R) := by
    intro e he
    by_cases h : x ∈ e
    · exact ⟨x,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hR.1 e (mem_insert_of_mem
      (mem_filter.mpr ⟨he,disjoint_singleton_right.mpr h⟩))
  rw [m.cost]
  apply Nat.add_le_add_right
  change tau G ≤ tau L
  by_contra! low
  have ht : IsTauSet G (insert x R) := by
    refine ⟨hit,le_antisymm ?_ (tau_le_card hit)⟩
    have := hR.2
    have := card_insert_le x R
    omega
  obtain ⟨z,hz⟩ := hR.1 T (mem_insert_self _ _)
  obtain ⟨hz,hzr⟩ := mem_inter.mp hz
  rcases mem_insert.mp hz with rfl|h
  · apply (st.hp.1.1 _ m.hb).ends_miss m.full m.h.cr hn ht
    rw [pair]
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hzr))
  exact disjoint_left.mp (avoid _ ht (mem_insert_self _ _)) (mem_erase.mp h).2
    (mem_insert_of_mem hzr)

end JSP621.Score
