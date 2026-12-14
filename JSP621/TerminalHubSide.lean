module
public import JSP621.TerminalHub

/-!
A positive side of a separated F with a terminal leaf must be a
singleton. The two other points of the row are incompatible, so its
three points can be deleted at a cost of one. Each of the other
points has degree at least two unless the side is a singleton.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Merge
variable {α : Type*} [DecidableEq α] {H N C : System α} {v : α} {e : Finset α}
namespace HubSplit

theorem leaf_side (h : HubSplit N v) (first : FirstQ H) (small : size N ≤ size H)
    (rob : Robust N) (hc : C ∈ comps (del N {v})) (leaf : LeafHit N C) :
    value unitCost C ≤ 1 ∧ (1 ≤ value unitCost C → C.card = 1) := by
  have sub := comp_subset hc
  have sc := (isClosedIn_of_mem_comps hc).1
  have ok := h.ok.sub sc
  have cr := h.ck.component h.ok.1.edges_nonempty hc
  have co := component_connected h.ok.1.edges_nonempty hc
  have near : size C < size H := by
    have hv := mem_verts_of_deg_pos (show 0 < deg N v by rw [h.dv];decide)
    exact (size_strict (lt_of_le_of_lt sc (del_strict hv))).trans_le small
  have ih : ∀ D ⊆ C, Critical D → Connected D → Core unitCost N D := fun D sd r c =>
    (ClassRestriction (sd.trans sub)).mpr ((ClassRestriction sd).mp
      (first.smaller C ok near D sd r c))
  obtain ⟨P,hp⟩ := exists_maximizing N C
  have st : Step C N P := ⟨ok.1,co,cr,fun D sd => ih D sd.1,hp⟩
  have le := (ih _ (Subset.refl _) cr co P hp).1.resolve_right (fun eq =>
    leaf.incompatible ok.1 eq.2.2)
  have b := leaf.free.contact_lt rob sub hp
  rw [incidence_terms h.hl hc,h.cross.card_terms h.hl hc,h.dv] at b
  have cnt : amount C P ≤ 2 * P.card := total_le_twice C P Prod.fst Prod.snd
  unfold excess at le
  refine ⟨by omega,?_⟩
  intro pos
  by_contra many
  obtain ⟨p,hp',dx⟩ := leaf
  let x := p.2
  have xm : x ∈ terms N C v := by
    rw [← inter_verts_sdiff_comp hc]
    exact mem_inter.mpr ⟨mem_verts_of_mem (mem_sigma.mp hp').1 (mem_inter.mp (mem_sigma.mp hp').2).1,
      point_mem hp'⟩
  have row := h.row hc
  obtain ⟨y,z,xy,xz,yz,eq⟩ := exists_eq_triple (ok.1.1.card3 _ row) xm
  have ym : y ∈ terms N C v := by rw [eq];simp
  have zm : z ∈ terms N C v := by rw [eq];simp
  have hi : ∀ w ∈ terms N C v, x ≠ w → 2 ≤ deg C w := by
    intro w wm ne
    by_contra! lo
    have := one_le_deg (mem_verts_of_mem row wm)
    have single := (cr.cutFree ok.1.edges_nonempty co).double_leaf ok.1 row xm wm ne dx (by omega)
    exact many (by rw [single,card_singleton])
  have hit := incomp_del_le ok.1 yz (h.pair hc ym zm yz)
  have delrow : del C (terms N C v) = del C {y,z} := by
    ext r
    simp only [del,mem_filter,eq,disjoint_insert_right,disjoint_singleton_right]
    refine ⟨fun m => ⟨m.1,m.2.2⟩,?_⟩
    rintro ⟨hr,yr,zr⟩
    exact ⟨hr,fun xr => yr ((leaf_only dx row xm hr xr).symm ▸ ym),yr,zr⟩
  have test := (st.delete (show terms N C v ⊆ verts C from inter_subset_left)
    ⟨x,xm⟩ (delrow.symm ▸ hit)).1
  rw [eq,card_insert_of_notMem (by simp [xy,xz]),card_pair yz,
    sum_insert (by simp [xy,xz]),sum_pair yz,gap,excess] at test
  have := hi y ym xy
  have := hi z zm xz
  change deg C x = 1 at dx
  omega

theorem low_pair (h : HubSplit N v) (first : FirstQ H) (small : size N ≤ size H)
    (rob : Robust N) (val : value unitCost N = 3) (he : e ∈ N) (ve : v ∈ e)
    (off : ∀ z ∈ e, z ≠ v → deg N z = 2) : N.card = 5 := by
  have edge := card_eq_card_del_add_deg N v
  have gain : 2 ≤ value unitCost (del N {v}) := by
    have sv : verts (del N {v}) ⊆ (verts N).erase v := fun _ hz =>
      mem_erase.mpr ⟨fun eq => disjoint_left.mp (disjoint_verts_del N _) hz
        (mem_singleton.mpr eq),verts_mono (del_subset N _) hz⟩
    have count := card_le_card sv
    rw [card_erase_of_mem (mem_verts_of_mem he ve)] at count
    have := card_pos.mpr (show (verts N).Nonempty from ⟨v,mem_verts_of_mem he ve⟩)
    have := tau_le_tau_del_add_one (fun _ g => card_pos.mp (by rw [h.hl.card3 _ g];decide)) v
    have := h.dv
    rw [ordinary_value] at val ⊢
    omega
  obtain ⟨A,B,ab,p⟩ := h.parts
  have ha : A ∈ comps (del N {v}) := by simp [p]
  have hb : B ∈ comps (del N {v}) := by simp [p]
  obtain ⟨ua,sa⟩ := h.leaf_side first small rob ha (h.leaf ha he ve off)
  obtain ⟨ub,sb⟩ := h.leaf_side first small rob hb (h.leaf hb he ve off)
  rw [← value_sum _ h.ok.1.edges_nonempty,p,sum_pair ab] at gain
  have cnt := sum_card_comps h.ok.1.edges_nonempty
  rw [p,sum_pair ab,sa (by omega),sb (by omega)] at cnt
  have := h.dv
  omega

end HubSplit
end JSP621.Score
