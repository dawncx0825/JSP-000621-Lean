module
public import JSP621.TerminalCircuit
public import JSP621.MergeSplit

/-!
Liu §8.3. If two incident triples have their other endpoints in the
same component, no second critical component can have enough links.
This applies to a circuit, to Q and to every peripheral point of F.
The center of F is dealt with separately.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G N C D : System α} {T : Finset α} {v : α}

def SpansTwo (N : System α) (v : α) : Prop :=
  ∃ C ∈ comps (del N {v}), ∃ e ∈ N, v ∈ e ∧ ∃ f ∈ N, v ∈ f ∧ e ≠ f ∧
    ∀ z ∈ e ∪ f, z ≠ v → z ∈ verts C

theorem contains_subsystem (hn : ∀ e ∈ N, e.Nonempty) (sub : D ⊆ N)
    (co : Connected D) : ∃ C ∈ comps N, D ⊆ C := by
  obtain ⟨e,he⟩ := co.1
  obtain ⟨x,xe⟩ := hn _ (sub he)
  have xD := mem_verts_of_mem he xe
  have xN := verts_mono sub xD
  exact ⟨_,mem_comps.mpr ⟨x,xN,rfl⟩,
    Merge.connected_subset co (isClosedIn_compOf _ _) sub (mem_verts_compOf xN) xD⟩

theorem SpansTwo.connected (span : SpansTwo N v) (co : Connected N)
    (nh : ∀ e ∈ N, e.Nonempty) (cr : Critical N) (d : deg N v = 3)
    (ck : Critical (del N {v})) : Connected (del N {v}) := by
  obtain ⟨C,hc,e,he,ve,f,hf,vf,ef,hit⟩ := span
  have kn : ∀ r ∈ del N {v}, r.Nonempty := fun _ hr => nh _ (mem_filter.mp hr).1
  have below := del_strict (mem_verts_of_mem he ve)
  have all : comps (del N {v}) = {C} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hc,?_⟩
    intro D hd
    by_contra ne
    have sub : D ⊂ N := lt_of_le_of_lt (isClosedIn_of_mem_comps hd).1 below
    have cap := (ck.component kn hd).capacity_one (fun r hr => nh r (sub.1 hr)) N
    have many : 1 < (links N D).card := by
      simpa using strict_matching co nh cr {D} (fun _ => 1) (singleton_nonempty _)
        (by simpa using And.intro (nonempty_of_mem_comps hd) sub) (by simp) (by simpa)
    have s : insert e (insert f (links N D)) ⊆ N.filter (v ∈ ·) := by
      refine insert_subset (mem_filter.mpr ⟨he,ve⟩)
        (insert_subset (mem_filter.mpr ⟨hf,vf⟩) ?_)
      intro g hg
      obtain ⟨hg,z,hz⟩ := mem_filter.mp hg
      obtain ⟨hg,ng⟩ := mem_sdiff.mp hg
      exact mem_filter.mpr ⟨hg,(comp_or_x hd hg (not_disjoint_iff.mpr
        ⟨z,(mem_inter.mp hz).1,(mem_inter.mp hz).2⟩)).resolve_left ng⟩
    have off : ∀ g ∈ links N D, g ≠ e ∧ g ≠ f := by
      intro g hg
      obtain ⟨_,z,hz⟩ := mem_filter.mp hg
      obtain ⟨zg,zd⟩ := mem_inter.mp hz
      have zv := fun eq : z = v => x_not_mem_verts_comp hd (eq ▸ zd)
      have miss : z ∉ e ∪ f := fun h =>
        disjoint_left.mp (disjoint_verts_of_comps hd hc ne) zd (hit _ h zv)
      exact ⟨fun eq => miss (mem_union_left _ (eq ▸ zg)),fun eq =>
        miss (mem_union_right _ (eq ▸ zg))⟩
    have le := (card_le_card s).trans d.le
    rw [card_insert_of_notMem (by
      intro h
      exact (off e ((mem_insert.mp h).resolve_left ef)).1 rfl),
      card_insert_of_notMem (fun h => (off f h).2 rfl)] at le
    omega
  have full := biUnion_comps kn
  rw [all,singleton_biUnion,id_eq] at full
  exact full ▸ component_connected kn hc

theorem Circuit.spans (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (ok : ClassQ (del (insert T G) {v})) (dv : deg (insert T G) v = 3) :
    SpansTwo (insert T G) v := by
  have hv : v ∈ verts C := by
    by_contra no
    have sub : C ⊆ del (insert T G) {v} := fun _ he =>
      mem_del_of_not_mem (c.sub he) (fun h => no (mem_verts_of_mem he h))
    exact c.nonsparse a.linear (ok.sub sub).2.1
  obtain ⟨vs,co⟩ := c.after_delete a hv ((E757.deg_mono c.sub v).trans dv.le)
  have sub : del C {v} ⊆ del (insert T G) {v} := fun _ he =>
    mem_filter.mpr ⟨c.sub (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨D,hd,sd⟩ := contains_subsystem ok.1.edges_nonempty sub co
  obtain ⟨e,he,f,hf,ef⟩ := one_lt_card.mp (c.min_deg a.linear hv)
  obtain ⟨he,ve⟩ := mem_filter.mp he
  obtain ⟨hf,vf⟩ := mem_filter.mp hf
  refine ⟨D,hd,e,c.sub he,ve,f,c.sub hf,vf,ef,?_⟩
  intro z hz nz
  apply verts_mono sd
  rw [vs]
  exact mem_erase.mpr ⟨nz,(mem_union.mp hz).elim (mem_verts_of_mem he) (mem_verts_of_mem hf)⟩

end JSP621.Score
