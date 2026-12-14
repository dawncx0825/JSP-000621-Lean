module
public import JSP621.PortReduction

/-! Upper bounds on the exterior with available and unavailable arms.
The distinguished leaf for the unavailable case reuses the label r. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C : System α} {f l : Finset α} {r s t : α}

def feasible (D : System α) (e : Finset α) : Prop :=
  ∃ U, IsTauSet D U ∧ (e ∩ U).Nonempty

namespace PortCut
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
variable (a : PortCut N C r s t f l)
include a

theorem available_upper (first : FirstQ H) (sz : size N < size H) (cl : ClassQ J)
    (cr : Critical N) (co : Connected N) (rob : Robust N) (cj : Critical J) (dj : Connected J)
    (af : feasible B f) (al : feasible B l) (cost : tau M = tau B + 1) :
    ambient B W ≤ 0 := by
  by_contra! pos
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (cl.1.mono a.msub).edges_nonempty
  have no : ∀ U, IsTauSet B U → IsTransversal K U → False := by
    intro U hu cov
    have := tau_le_card cov
    have := hu.2
    omega
  have fk : f ∈ K := by
    by_contra nf
    obtain ⟨U,hu,lu⟩ := al
    apply no U hu
    intro e he
    have em := (mem_insert.mp (hk he)).resolve_left fun eq => nf (eq ▸ he)
    rcases mem_insert.mp em with rfl|eb
    · exact lu
    exact hu.1 e eb
  have lk : l ∈ K := by
    by_contra nl
    obtain ⟨U,hu,fu⟩ := af
    apply no U hu
    intro e he
    rcases mem_insert.mp (hk he) with rfl|em
    · exact fu
    exact hu.1 e ((mem_insert.mp em).resolve_left fun eq => nl (eq ▸ he))
  have count : M \ K = B \ K := by
    ext e
    simp only [mem_sdiff,mem_insert]
    grind
  have card := card_sdiff_add_card_eq_card hk
  rw [count,a.mcard] at card
  have n := (card_le_card ((verts_mono hk).trans a.vertsM)).trans (card_union_le _ _)
  rw [card_pair a.st] at n
  have heavy : 2 + 2 * ((B \ K).card : ℤ) ≤ value unitCost K := by
    rw [ordinary_value]
    unfold ambient at pos
    omega
  have full := a.reduction first sz cl cr co rob cj dj hk ck fk lk heavy
  rw [full] at ck
  exact pos.not_ge (a.outer_bound first rob sz cl (cj.cutFree cl.1.edges_nonempty dj) ck cost)

theorem leaf_data (af : ¬ feasible B f) (al : ¬ feasible B l) : Leaf.Data B f l s t r := by
  have sub : ({r,s,t} : Finset α) ⊆ verts C := insert_subset a.rc
    (insert_subset a.sc (singleton_subset_iff.mpr a.tc))
  refine ⟨a.st,a.rs,a.rt,a.fresh.mono_right sub,?_,?_,?_⟩
  · apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨a.sf,by simp⟩))
    intro x hx
    obtain ⟨xf,xu⟩ := mem_inter.mp hx
    exact mem_singleton.mpr (card_le_one.mp (a.apart f (mem_sdiff.mp a.fa).1) _
      (mem_inter.mpr ⟨xf,sub xu⟩) _ (mem_inter.mpr ⟨a.sf,a.sc⟩))
  · apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨a.tl,by simp⟩))
    intro x hx
    obtain ⟨xl,xu⟩ := mem_inter.mp hx
    exact mem_singleton.mpr (card_le_one.mp (a.apart l (mem_sdiff.mp a.la).1) _
      (mem_inter.mpr ⟨xl,sub xu⟩) _ (mem_inter.mpr ⟨a.tl,a.tc⟩))
  rintro x hx ⟨U,hu,xu⟩
  exact (mem_union.mp hx).elim (fun h => af ⟨U,hu,x,mem_inter.mpr ⟨h,xu⟩⟩)
    (fun h => al ⟨U,hu,x,mem_inter.mpr ⟨h,xu⟩⟩)

theorem swap_size : size (Leaf.swap B f l s t r) ≤ size N := by
  have sub : verts (Leaf.swap B f l s t r) ⊆ verts N := by
    unfold Leaf.swap
    rw [verts_insert]
    exact union_subset ((show ({r,s,t} : Finset α) ⊆ verts C from insert_subset a.rc
      (insert_subset a.sc (singleton_subset_iff.mpr a.tc))).trans
      (verts_mono a.circuit.sub)) (verts_mono a.mn)
  have m := card_le_card a.msub
  have n := card_eq_card_del_add_deg N r
  rw [a.cubic r a.rc] at n
  have le := card_insert_le ({r,s,t} : Finset α) M
  have := card_le_card sub
  unfold size Leaf.swap at *
  omega

theorem unavailable_bound (first : FirstQ H) (sz : size N < size H) (cl : ClassQ J)
    (cr : Critical N) (co : Connected N) (rob : Robust N)
    (af : ¬ feasible B f) (al : ¬ feasible B l) (lo : -7 ≤ ambient B W) :
    ambient B W ≤ -5 ∧ tau M = tau B + 1 := by
  have d := a.leaf_data af al
  exact exterior_upper first a.lin cr co rob sz.le d (d.class_swap (cl.sub a.msub))
    (a.swap_size.trans_lt sz) a.mn a.out_sub a.sides a.arm_gap.1 a.arm_gap.2 lo

end PortCut
end JSP621.Score
