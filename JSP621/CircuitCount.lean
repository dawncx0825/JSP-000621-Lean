module
public import JSP621.CircuitShell
public import JSP621.ExteriorLower

/-! Count ports, arms and the residual part of the circuit. The
assigned vertices include all points isolated by deleting the ports. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {N C : System α}

def residue (N C : System α) := del C (ports N C)
def outside (N C : System α) := del (N \ C) (ports N C)
def arms (N C : System α) := (N \ C) \ outside N C
def removed (N C : System α) := C \ residue N C

namespace CubicShell
variable (d : CubicShell N C)
include d

theorem count : (ports N C).card = 3 := by
  rw [d.circuit.ports_eq d.lin d.cubic]
  exact d.circuit.three_low d.lin d.gap (fun _ h => (d.cubic _ h).le)

theorem degrees {x : α} (hx : x ∈ ports N C) : deg C x = 2 ∧ deg (N \ C) x = 1 := by
  rw [d.circuit.ports_eq d.lin d.cubic] at hx
  obtain ⟨h,dx⟩ := mem_filter.mp hx
  have := d.cubic _ h
  have := split_degree d.circuit.sub x
  omega

theorem arm_iff {e : Finset α} (he : e ∈ N \ C) :
    e ∈ arms N C ↔ (e ∩ ports N C).card = 1 := by
  have lo : (e ∩ ports N C).card ≤ 1 :=
    (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)).trans (d.apart _ he)
  simp only [arms,outside,mem_sdiff,del,mem_filter,he,true_and,disjoint_iff_inter_eq_empty,
    ← card_eq_zero]
  omega

theorem arm_count : (arms N C).card = 3 := by
  have eq := incidence_degree (N \ C) (ports N C)
  rw [sum_congr rfl (show ∀ x ∈ ports N C, deg (N \ C) x = 1 from
    fun _ h => (d.degrees h).2),sum_const,smul_eq_mul,d.count,mul_one] at eq
  have a : (positions (N \ C) (ports N C)).card = (arms N C).card := by
    unfold positions
    rw [card_sigma]
    have s : arms N C ⊆ N \ C := sdiff_subset
    rw [← sum_subset s (show ∀ e ∈ N \ C, e ∉ arms N C → (e ∩ ports N C).card = 0 by
      intro e he hn
      have old : e ∈ outside N C := by_contra fun h => hn (mem_sdiff.mpr ⟨he,h⟩)
      exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (mem_filter.mp old).2))]
    rw [sum_congr rfl (show ∀ e ∈ arms N C, (e ∩ ports N C).card = 1 from
      fun _ h => (d.arm_iff (s h)).mp h),sum_const,smul_eq_mul,mul_one]
  exact a.symm.trans eq

theorem arm_at {r : α} (hr : r ∈ ports N C) :
    ∃! e, e ∈ arms N C ∧ r ∈ e := by
  obtain ⟨e,he,re⟩ := in_verts_iff.mp (mem_inter.mp hr).2
  have em : e ∈ arms N C := mem_sdiff.mpr ⟨he,
    fun h => disjoint_left.mp (mem_filter.mp h).2 re hr⟩
  refine ⟨e,⟨em,re⟩,fun f hf => ?_⟩
  exact card_le_one.mp (d.degrees hr).2.le f (mem_filter.mpr ⟨(mem_sdiff.mp hf.1).1,hf.2⟩)
    e (mem_filter.mpr ⟨he,re⟩)

theorem res_sub : verts (residue N C) ⊆ verts C \ ports N C := by
  exact fun _ h => mem_sdiff.mpr ⟨verts_mono (del_subset _ _) h,
    disjoint_left.mp (disjoint_verts_del _ _) h⟩

theorem out_sub : verts (outside N C) ⊆ verts N \ verts C := by
  intro x hx
  have out := verts_mono (del_subset (N \ C) (ports N C)) hx
  exact mem_sdiff.mpr ⟨verts_mono sdiff_subset out,fun xc =>
    disjoint_left.mp (disjoint_verts_del _ _) hx (mem_inter.mpr ⟨xc,out⟩)⟩

theorem min_removed : 4 ≤ (removed N C).card := by
  have n := d.circuit.large d.lin
  have sub := del_subset C (ports N C)
  have eq := d.gap
  have m := card_sdiff_add_card_eq_card sub
  change 4 ≤ (C \ del C (ports N C)).card
  rcases (residue N C).eq_empty_or_nonempty with h|h
  · unfold residue at h
    rw [h,card_empty] at m
    rw [h]
    omega
  have st : residue N C ⊂ C := del_ssubset inter_subset_left (card_pos.mp (by rw [d.count];decide))
  have le := (d.circuit.minimal _ st h).trans (card_le_card d.res_sub)
  rw [card_sdiff_of_subset (show ports N C ⊆ verts C from inter_subset_left),d.count] at le
  unfold residue at le
  omega

theorem link_sub : links N (residue N C) ⊆ removed N C := by
  intro e he
  obtain ⟨h,x,hx⟩ := mem_filter.mp he
  obtain ⟨en,ne⟩ := mem_sdiff.mp h
  obtain ⟨xe,xr⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨?_,ne⟩
  by_contra ec
  obtain ⟨xc,np⟩ := mem_sdiff.mp (d.res_sub xr)
  exact np (mem_inter.mpr ⟨xc,mem_verts_of_mem (mem_sdiff.mpr ⟨en,ec⟩) xe⟩)

theorem res_pos : (positions (N \ residue N C) (verts (residue N C))).card + 6 ≤
    3 * (removed N C).card := by
  have eq : (positions (removed N C) (ports N C)).card = 6 := by
    rw [incidence_degree]
    have two : ∀ x ∈ ports N C, deg (removed N C) x = 2 := by
      intro x hx
      have deg0 : deg (residue N C) x = 0 := by
        by_contra! no
        exact (mem_sdiff.mp (d.res_sub (mem_verts_of_deg_pos (Nat.pos_of_ne_zero no)))).2 hx
      have := split_degree (show residue N C ⊆ C from del_subset _ _) x
      have := (d.degrees hx).1
      unfold removed
      omega
    rw [sum_congr rfl two,sum_const,smul_eq_mul,d.count]
  let R := residue N C
  let D := removed N C
  have inc : positions (N \ R) (verts R) ⊆ positions D (verts R) := by
    intro p hp
    obtain ⟨he,hi⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨d.link_sub (mem_filter.mpr ⟨he,p.2,hi⟩),hi⟩
  have dis : Disjoint (ports N C) (verts R) := (disjoint_verts_del _ _).symm
  have lim : (positions D (verts R)).card + (positions D (ports N C)).card ≤ 3 * D.card := by
    unfold positions
    rw [card_sigma,card_sigma,←sum_add_distrib]
    calc
      _ ≤ ∑ _e ∈ D, 3 := by
        apply sum_le_sum
        intro e he
        rw [← card_union_of_disjoint (dis.symm.mono inter_subset_right inter_subset_right)]
        exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans
          (d.lin.card3 _ (d.circuit.sub (mem_sdiff.mp he).1)).le
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [←eq]
  exact (Nat.add_le_add_right (card_le_card inc) _).trans lim

end CubicShell
end JSP621.Score
