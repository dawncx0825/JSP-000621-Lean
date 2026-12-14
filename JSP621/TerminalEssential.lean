module
public import JSP621.TerminalRim

/-!
Essential cubic deletion. Removing the center of F leaves two disjoint
rows. They need not be connected in the surviving system. In this case
the conclusion is an all-crossing split with two explicitly identified
components. A circuit or Q would force connectedness.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G N B C : System α} {T : Finset α} {v : α}

private theorem cross_pair (co : Connected N) (hv : v ∈ verts N) (hb : B ∈ comps (del N {v}))
    (hc : C ∈ comps (del N {v})) (ne : B ≠ C)
    (pair : ∀ e ∈ N, v ∈ e → ∃ x ∈ verts B, ∃ y ∈ verts C, e = {v,x,y}) :
    Merge.Cross N v ∧ comps (del N {v}) = {B,C} := by
  have full : comps (del N {v}) = {B,C} := by
    refine Subset.antisymm ?_ (insert_subset hb (singleton_subset_iff.mpr hc))
    intro D hd
    have n := nonempty_of_mem_comps hd
    have nv := x_not_mem_verts_comp hd
    obtain ⟨g,hg⟩ := link_exists co n
      (lt_of_le_of_lt (isClosedIn_of_mem_comps hd).1 (del_strict hv))
    obtain ⟨hg,z,hz⟩ := mem_filter.mp hg
    obtain ⟨hg,ng⟩ := mem_sdiff.mp hg
    obtain ⟨zg,zd⟩ := mem_inter.mp hz
    have vg := (comp_or_x hd hg (not_disjoint_iff.mpr ⟨z,zg,zd⟩)).resolve_left ng
    obtain ⟨x,xb,y,yc,rfl⟩ := pair _ hg vg
    rw [mem_insert,mem_insert,mem_singleton] at zg
    rcases zg with rfl|rfl|rfl
    · exact (nv zd).elim
    · exact mem_insert.mpr (Or.inl (by_contra fun neq =>
        disjoint_left.mp (disjoint_verts_of_comps hd hb neq) zd xb))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by_contra fun neq =>
      disjoint_left.mp (disjoint_verts_of_comps hd hc neq) zd yc)))
  refine ⟨?_,full⟩
  intro D hd e he ve
  rw [full,mem_insert,mem_singleton] at hd
  obtain ⟨x,xb,y,yc,rfl⟩ := pair _ he ve
  have dis := disjoint_verts_of_comps hb hc ne
  rcases hd with rfl|rfl
  · have off := disjoint_right.mp dis yc
    have eq : ({v,x,y} : Finset α) ∩ verts D = {x} := by
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      have := x_not_mem_verts_comp hb
      grind
    rw [eq,card_singleton]
  have off := disjoint_left.mp dis xb
  have eq : ({v,x,y} : Finset α) ∩ verts D = {y} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    have := x_not_mem_verts_comp hc
    grind
  rw [eq,card_singleton]

theorem FHubs.dichotomy (hub : FHubs N v) (co : Connected N)
    (nh : ∀ e ∈ N, e.Nonempty) (d : deg N v = 3) :
    SpansTwo N v ∨ (Merge.Cross N v ∧ ∃ B C, B ≠ C ∧ comps (del N {v}) = {B,C}) := by
  obtain ⟨g,hg,rfl,h0,h1,h2,h3,h4⟩ := hub
  have kn : ∀ e ∈ del N {g 0}, e.Nonempty := fun e he => nh _ (mem_filter.mp he).1
  have sub : ∀ e ∈ N, g 0 ∉ e → ∃ C ∈ comps (del N {g 0}), e ∈ C := by
    intro e he n
    simpa only [id_eq] using mem_biUnion.mp
      (show e ∈ (comps (del N {g 0})).biUnion id by
        rw [biUnion_comps kn]; exact mem_del_of_not_mem he n)
  obtain ⟨B,hb,eb⟩ := sub _ h3 (by simp [hg.eq_iff])
  obtain ⟨C,hc,ec⟩ := sub _ h4 (by simp [hg.eq_iff])
  have s := star3_of_edges d h0 h1 h2
    (fun eq => by
      have h : g 1 ∈ ({g 0,g 3,g 4} : Finset α) := eq ▸ (by simp : g 1 ∈ ({g 0,g 1,g 2} : Finset α))
      simp [hg.eq_iff] at h)
    (fun eq => by
      have h : g 1 ∈ ({g 0,g 5,g 6} : Finset α) := eq ▸ (by simp : g 1 ∈ ({g 0,g 1,g 2} : Finset α))
      simp [hg.eq_iff] at h)
    (fun eq => by
      have h : g 3 ∈ ({g 0,g 5,g 6} : Finset α) := eq ▸ (by simp : g 3 ∈ ({g 0,g 3,g 4} : Finset α))
      simp [hg.eq_iff] at h)
  have pair : ∀ e ∈ N, g 0 ∈ e → ∃ x ∈ verts B, ∃ y ∈ verts C, e = {g 0,x,y} := by
    intro e he ve
    rcases s.eq_of_mem _ he ve with rfl|rfl|rfl
    · exact ⟨g 1,mem_verts_of_mem eb (by simp),g 2,mem_verts_of_mem ec (by simp),rfl⟩
    · exact ⟨g 3,mem_verts_of_mem eb (by simp),g 4,mem_verts_of_mem ec (by simp),rfl⟩
    exact ⟨g 5,mem_verts_of_mem eb (by simp),g 6,mem_verts_of_mem ec (by simp),rfl⟩
  by_cases eq : B = C
  · subst C
    have cover : ∀ e ∈ N, g 0 ∈ e → ∀ z ∈ e, z ≠ g 0 → z ∈ verts B := by
      intro e he ve z ze ne
      obtain ⟨x,hx,y,hy,rfl⟩ := pair _ he ve
      simp only [mem_insert,mem_singleton] at ze
      exact (ze.resolve_left ne).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
    exact Or.inl ⟨B,hb,_,h0,by simp,_,h1,by simp,s.ne₁₂,fun z hz ne =>
      (mem_union.mp hz).elim (fun h => cover _ h0 (by simp) _ h ne)
        (fun h => cover _ h1 (by simp) _ h ne)⟩
  obtain ⟨cross,parts⟩ := cross_pair co (mem_verts_of_mem h0 (by simp)) hb hc eq pair
  exact Or.inr ⟨cross,B,C,eq,parts⟩

theorem TerminalTriple.essential_cases (a : TerminalTriple H G T) (v : α)
    (ok : ClassQ (del (insert T G) {v})) (dv : deg (insert T G) v = 3)
    (crit : Critical (del (insert T G) {v})) :
    Connected (del (insert T G) {v}) ∨
      (Merge.Cross (insert T G) v ∧ FHubs (insert T G) v ∧
        Sparse (insert T G) ∧ QFree (insert T G) ∧
        ∃ B C, B ≠ C ∧ comps (del (insert T G) {v}) = {B,C}) := by
  have hn : ∀ e ∈ insert T G, e.Nonempty :=
    fun _ he => card_pos.mp (by rw [a.linear.card3 _ he];decide)
  have force := fun s : SpansTwo (insert T G) v => s.connected a.co hn a.crit dv crit
  by_cases sp : Sparse (insert T G)
  · by_cases q : QFree (insert T G)
    · have f : ¬ F7Free (insert T G) := fun f => a.obstruction ⟨⟨a.linear,f⟩,sp,q⟩
      rcases spans_F f ok.1.2 with s|hub
      · exact Or.inl (force s)
      rcases hub.dichotomy a.co hn dv with s|⟨cr,parts⟩
      · exact Or.inl (force s)
      exact Or.inr ⟨cr,hub,sp,q,parts⟩
    exact Or.inl (force (spans_Q q ok.2.2))
  obtain ⟨C,c⟩ := exists_circuit sp
  exact Or.inl (force (c.spans a ok dv))

theorem TerminalTriple.after_essential (a : TerminalTriple H G T) (v : α)
    (ok : ClassQ (del (insert T G) {v})) (dv : deg (insert T G) v = 3)
    (crit : Critical (del (insert T G) {v})) :
    Connected (del (insert T G) {v}) ∨ Merge.Cross (insert T G) v :=
  (a.essential_cases v ok dv crit).imp_right And.left

end JSP621.Score
