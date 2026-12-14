module
public import JSP621.TerminalShort
public import JSP621.SideCharge

/-!
Side components after shortening a terminal pair. In the one-arm host
the side interiors have zero score. Restoring the other arm can add
at most its last endpoint, since its first endpoint is in the special
component and the points on the original leaf edge are outside G.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G K S C : System α} {f l : Finset α}
  {x y t u v w r s : α}

theorem Terminal.symm (d : Terminal H G f l x y t) : Terminal H G l f y x t := by
  have a := d.data
  have data : Leaf.Data G l f y x t :=
    ⟨a.xy.symm,a.ty,a.tx,by rw [pair_comm y x];exact a.fresh,
     by rw [pair_comm y x];exact a.second,by rw [pair_comm y x];exact a.first,
     by rw [union_comm];exact a.miss⟩
  refine ⟨data,?_,d.edge_count,?_,d.cost,d.val,d.right,d.left⟩
  · rw [d.shape,Leaf.swap,Leaf.swap,pair_comm x y,insert_comm f l]
  rw [pair_comm y x]
  exact d.support

theorem Short.symm (a : Short H G f l x y t u v w r s) : Short H G l f y x t v u w s r := by
  have pair : ({v,u,w} : Finset α) = {u,v,w} := insert_comm _ _ _
  have model : shortModel G t v u w = shortModel G t u v w := by
    rw [shortModel,shortModel,pair,pair_comm v u]
  refine ⟨a.term.symm,by rw [pair];exact a.edge,a.right,a.left,a.uv.symm,a.vw,a.uw,
    by rw [model];exact a.cl,by rw [model];exact a.small,by rw [model];exact a.tau_eq,
    by rw [model];exact a.val,?_⟩
  rw [model,pair_comm v u]
  exact a.retained

theorem side_disjoint (hs : S ∈ comps K) : Disjoint (sideVerts K S) (verts S) := by
  apply disjoint_left.mpr
  intro z hz zs
  obtain ⟨D,hd,zd⟩ := mem_biUnion.mp hz
  exact disjoint_left.mp (disjoint_verts_of_comps (mem_of_mem_erase hd) hs
    (mem_erase.mp hd).1) zd zs

theorem Short.side_verts (_a : Short H G f l x y t u v w r s)
    (hk : K ⊆ shortModel G t u v w) (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S) :
    sideVerts K S ⊆ verts G \ {u,v} := by
  intro z hz
  have off : z ∉ ({t,u,v} : Finset α) := fun hit =>
    disjoint_left.mp (side_disjoint hs) hz (mem_verts_of_mem tk hit)
  obtain ⟨D,hd,zd⟩ := mem_biUnion.mp hz
  have sub := (isClosedIn_of_mem_comps (mem_of_mem_erase hd)).1.trans hk
  have zm := verts_mono sub zd
  rw [shortModel,verts_insert] at zm
  exact mem_sdiff.mpr ⟨verts_mono (erase_subset ..) ((mem_union.mp zm).resolve_left off),
    fun hit => off (mem_insert_of_mem hit)⟩

theorem Short.side_nil (a : Short H G f l x y t u v w r s) (rob : Robust H)
    (hk : K ⊆ shortModel G t u v w) (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S)
    (hc : C ∈ (comps K).erase S) (sub : C ⊆ insert f G)
    {b : Occ α} (hb : Valid (insert f G) C b) : score (insert f G) b.1 b.2 = 0 := by
  have ah := insert_subset a.term.sub.1 a.term.sub.2.2
  have pos := rob b ⟨hb.1.trans ah,hb.1.trans ah,hb.2.2⟩
  have sv : b.2 ⊆ verts G \ {u,v} := hb.support.trans
    ((show verts C ⊆ sideVerts K S from fun _ h => mem_biUnion.mpr ⟨_,hc,h⟩).trans
      (a.side_verts hk hs tk))
  have only : positions (H \ insert f G) b.2 ⊆ {⟨l,s⟩} := by
    rintro ⟨e,z⟩ he
    obtain ⟨he,hz⟩ := mem_sigma.mp he
    obtain ⟨he,ne⟩ := mem_sdiff.mp he
    obtain ⟨ze,zb⟩ := mem_inter.mp hz
    change e ∈ H at he
    change z ∈ e at ze
    change z ∈ b.2 at zb
    obtain ⟨zg,n⟩ := mem_sdiff.mp (sv zb)
    have off := disjoint_left.mp a.term.data.fresh zg
    rw [a.term.shape,Leaf.swap,mem_insert,mem_insert,mem_insert] at he
    rcases he with rfl|rfl|rfl|eg
    · exact (off ze).elim
    · exact (ne (mem_insert_self _ _)).elim
    · rw [a.right,mem_insert,mem_insert,mem_singleton] at ze
      rcases ze with rfl|rfl|rfl
      · exact (off (by simp)).elim
      · exact (n (by simp)).elim
      exact mem_singleton_self _
    exact (ne (mem_insert_of_mem eg)).elim
  have le := card_le_card only
  rw [card_singleton] at le
  rw [positions_add ah (hb.2.1.trans sub)] at pos
  exact Nat.sub_eq_zero_of_le (by omega)

theorem Short.side (a : Short H G f l x y t u v w r s) (h : FirstQ H) (z : Blank H)
    (hk : K ⊆ shortModel G t u v w) (ck : Critical K)
    (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S) :
    2 * value unitCost K ≤ 2 * value unitCost S + (((G.erase {u,v,w}) \ K).card : ℤ) +
      (positions ((insert f G) \ K) (sideVerts K S)).card := by
  have kn := (a.cl.1.mono hk).edges_nonempty
  have sub : ∀ C ∈ (comps K).erase S, C ⊂ insert f G := by
    intro C hc
    obtain ⟨ne,hc⟩ := mem_erase.mp hc
    have cg : C ⊆ G := by
      intro e he
      have he' := hk ((isClosedIn_of_mem_comps hc).1 he)
      exact mem_of_mem_erase ((mem_insert.mp he').resolve_left (fun eq =>
        disjoint_left.mp (disjoint_of_comps kn hc hs ne) (eq ▸ he) tk))
    exact ⟨cg.trans (subset_insert _ _),fun back => disjoint_left.mp a.term.data.fresh
      (mem_verts_of_mem (cg (back (mem_insert_self _ _))) a.term.data.xf) (by simp)⟩
  apply side_charge h (insert_subset a.term.sub.1 a.term.sub.2.2) a.term.left.1
    a.term.left.2.1 kn ck hs sub
    (fun C hc _ hb => a.side_nil (h.three_contacts z) hk hs tk hc (sub C hc).1 hb)
  let J := (G.erase {u,v,w}) \ K
  have s : insert f G \ K ⊆ insert f (insert {u,v,w} J) := by
    intro e he
    obtain ⟨he,ne⟩ := mem_sdiff.mp he
    rcases mem_insert.mp he with rfl|eg
    · exact mem_insert_self _ _
    by_cases eq : e = {u,v,w}
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl eq))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,eg⟩,ne⟩))
  exact (card_le_card s).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1))

end JSP621.Score
