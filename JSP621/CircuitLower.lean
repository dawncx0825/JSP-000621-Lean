module
public import JSP621.CircuitCount
public import JSP621.JointCut

/-! The exterior potential bound in §9.1 with all three port arms.
All counts refer to assigned points even when a deletion isolates one. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C G : System α} {T : Finset α}
  {r s t : α}

theorem drop_triple (hn : ∀ e ∈ N, e.Nonempty)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (one : tau N = tau (del N {r}) + 1) (both : CanPrescribe (del N {r}) {s,t}) :
    tau N = tau (del N {r,s,t}) + 3 := by
  let U : Finset α := {r,s,t}
  obtain ⟨R,hr,_⟩ := exists_tauSet (E := del N U) fun _ h => hn _ (mem_filter.mp h).1
  have up := (tau_le_card (transversal_del_extend hr.1)).trans (card_union_le _ _)
  have nu : U.card = 3 := by simp [U,rs,rt,st]
  obtain ⟨A,ha,sa⟩ := both
  have hit : IsTransversal (del N U) (A \ {s,t}) := by
    intro e he
    obtain ⟨he,dis⟩ := mem_filter.mp he
    obtain ⟨x,hx⟩ := ha.1 e (mem_filter.mpr ⟨he,dis.mono_right (by simp [U])⟩)
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    exact ⟨x,mem_inter.mpr ⟨xe,mem_sdiff.mpr ⟨xa,
      fun h => disjoint_left.mp dis xe (mem_insert_of_mem h)⟩⟩⟩
  have le := tau_le_card hit
  rw [card_sdiff_of_subset sa,card_pair st,ha.2] at le
  have c := card_le_card sa
  rw [card_pair st,ha.2] at c
  rw [hr.2,nu] at up
  change tau N = tau (del N U) + 3
  omega

namespace CubicShell
variable (d : CubicShell N C)
include d

theorem split : del N (ports N C) = residue N C ∪ outside N C := by
  ext e
  have s : e ∈ C → e ∈ N := fun he => d.circuit.sub he
  simp only [residue,outside,del,mem_filter,mem_sdiff,mem_union]
  tauto

theorem balance (val : value unitCost N = 3)
    (cost : tau N = tau (del N (ports N C)) + 3) :
    ambient (residue N C) (verts C \ ports N C) +
      ambient (outside N C) (verts N \ verts C) = 2 * ((removed N C).card : ℤ) - 12 := by
  have hn : ∀ e ∈ N, e.Nonempty := fun _ h => card_pos.mp (by rw [d.lin.card3 _ h];decide)
  have subR : residue N C ⊆ N := (del_subset _ _).trans d.circuit.sub
  have subB : outside N C ⊆ N := (del_subset _ _).trans sdiff_subset
  have dis : Disjoint (verts (residue N C)) (verts (outside N C)) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (d.out_sub g)).2 (mem_sdiff.mp (d.res_sub h)).1
  rw [d.split,tau_union_of_disjoint (fun _ h => hn _ (subR h))
    (fun _ h => hn _ (subB h)) dis] at cost
  have mr : (removed N C).card + (residue N C).card = C.card :=
    card_sdiff_add_card_eq_card (del_subset _ _)
  have mb : (arms N C).card + (outside N C).card = (N \ C).card :=
    card_sdiff_add_card_eq_card (del_subset _ _)
  rw [d.arm_count] at mb
  have := card_sdiff_add_card_eq_card d.circuit.sub
  have := card_sdiff_add_card_eq_card (verts_mono d.circuit.sub)
  have nr := card_sdiff_add_card_eq_card (show ports N C ⊆ verts C from inter_subset_left)
  rw [d.count] at nr
  rw [ordinary_value] at val
  unfold ambient
  omega

theorem lower (h : FirstQ H) (cr : Critical N) (co : Connected N) (rob : Robust N)
    (sn : size N ≤ size H) (val : value unitCost N = 3)
    (ok : ∀ r ∈ ports N C, ClassQ (del N {r}) ∧ Compatible (del N {r}) ∧
      tau N = tau (del N {r}) + 1) : -7 ≤ ambient (outside N C) (verts N \ verts C) := by
  obtain ⟨r,s,t,rs,rt,st,p⟩ := card_eq_three.mp d.count
  have hr : r ∈ ports N C := by rw [p];simp
  obtain ⟨cl,comp,one⟩ := ok r hr
  have sub : residue N C ⊆ del N {r} :=
    fun _ he => mem_filter.mpr ⟨d.circuit.sub (mem_filter.mp he).1,
      (mem_filter.mp he).2.mono_right (singleton_subset_iff.mpr hr)⟩
  have vc := survives_delete d.lin d.circuit.sub (fun _ => d.circuit.min_deg d.lin) r
  have rem : del C {r} ⊆ del N {r} := filter_subset_filter _ d.circuit.sub
  have other : ∀ x ∈ ({s,t} : Finset α), x ∈ verts (del N {r}) := by
    intro x hx
    have nx : x ≠ r := by simp only [mem_insert,mem_singleton] at hx;grind
    have xc : x ∈ verts C := (mem_inter.mp (show x ∈ ports N C by rw [p];exact mem_insert_of_mem hx)).1
    exact verts_mono rem (vc.symm ▸ mem_erase.mpr ⟨nx,xc⟩)
  have hx := verts_mono d.circuit.sub (mem_inter.mp hr).1
  have hn : ∀ e ∈ N, e.Nonempty := fun _ h => card_pos.mp (by rw [d.lin.card3 _ h];decide)
  have cost := drop_triple hn rs rt st one (comp s (other _ (by simp)) t (other _ (by simp)))
  rw [←p] at cost
  exact exterior_lower h d.lin cr co rob sn (cl.sub sub)
    (lt_of_le_of_lt sub (del_strict hx)) d.res_sub d.min_removed d.res_pos
    (card_le_card d.link_sub) (d.balance val cost)
end CubicShell

theorem Circuit.exterior_lower (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) :
    -7 ≤ ambient (outside (insert T G) C) (verts (insert T G) \ verts C) := by
  have d := c.shell_of_joint a f q first j rob
  apply d.lower first a.crit a.co rob (by have := a.small;omega) a.val
  intro r hr
  have rc := (mem_inter.mp hr).1
  have info := c.compatible a f q first j rob rc (d.cubic r rc)
  exact ⟨c.essential a f q rc,info.1,info.2.1⟩

end JSP621.Score
