module
public import JSP621.CircuitLower
public import JSP621.ExteriorUpper
public import JSP621.ExteriorTight

/-! Geometry of the cut at a port r. The remaining two arms are
the only edges joining the surviving circuit to the outside. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {N C : System α} {f l e : Finset α} {r s t : α}

structure PortCut (N C : System α) (r s t : α) (f l : Finset α) : Prop extends CubicShell N C where
  rs : r ≠ s
  rt : r ≠ t
  st : s ≠ t
  all : ports N C = {r,s,t}
  fa : f ∈ arms N C
  la : l ∈ arms N C
  sf : s ∈ f
  tl : t ∈ l

namespace PortCut
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
variable (a : PortCut N C r s t f l)
include a

theorem rc : r ∈ verts C := (mem_inter.mp (show r ∈ ports N C by rw [a.all];simp)).1
theorem sc : s ∈ verts C := (mem_inter.mp (show s ∈ ports N C by rw [a.all];simp)).1
theorem tc : t ∈ verts C := (mem_inter.mp (show t ∈ ports N C by rw [a.all];simp)).1

theorem fl : f ≠ l := by
  intro eq
  exact a.st (card_le_one.mp (a.apart l (mem_sdiff.mp a.la).1)
    _ (mem_inter.mpr ⟨eq ▸ a.sf,a.sc⟩) _ (mem_inter.mpr ⟨a.tl,a.tc⟩))

theorem off {u : α} (ae : e ∈ arms N C) (ue : u ∈ e) (uc : u ∈ verts C) :
    e.erase u ⊆ W := by
  obtain ⟨en,_⟩ := mem_sdiff.mp (mem_sdiff.mp ae).1
  intro x hx
  obtain ⟨ne,xe⟩ := mem_erase.mp hx
  exact mem_sdiff.mpr ⟨mem_verts_of_mem en xe,fun xc =>
    ne (card_le_one.mp (a.apart e (mem_sdiff.mp ae).1)
      _ (mem_inter.mpr ⟨xe,xc⟩) _ (mem_inter.mpr ⟨ue,uc⟩))⟩

theorem sides : f.erase s ∪ l.erase t ⊆ W :=
  union_subset (a.off a.fa a.sf a.sc) (a.off a.la a.tl a.tc)

theorem ar : ∃ e ∈ arms N C, r ∈ e ∧ arms N C = {e,f,l} := by
  obtain ⟨e,⟨ae,re⟩,_⟩ := a.arm_at (show r ∈ ports N C by rw [a.all];simp)
  have rf : r ∉ f := fun h => (mem_sdiff.mp (a.off a.fa a.sf a.sc
    (mem_erase.mpr ⟨a.rs,h⟩))).2 a.rc
  have rl : r ∉ l := fun h => (mem_sdiff.mp (a.off a.la a.tl a.tc
    (mem_erase.mpr ⟨a.rt,h⟩))).2 a.rc
  have ef : e ≠ f := fun h => rf (h ▸ re)
  have el : e ≠ l := fun h => rl (h ▸ re)
  refine ⟨e,ae,re,(eq_of_subset_of_card_le (insert_subset ae
    (insert_subset a.fa (singleton_subset_iff.mpr a.la))) ?_).symm⟩
  rw [a.arm_count]
  simp [ef,el,a.fl]

theorem msub : M ⊆ J := by
  have aux : ∀ i ∈ arms N C, ∀ u ∈ i, u ∈ verts C → r ≠ u → i ∈ J := by
    intro i hi u ui uc ne
    exact mem_del_of_not_mem (mem_sdiff.mp (mem_sdiff.mp hi).1).1 fun ri =>
      (mem_sdiff.mp (a.off hi ui uc (mem_erase.mpr ⟨ne,ri⟩))).2 a.rc
  refine insert_subset (aux _ a.fa _ a.sf a.sc a.rs)
    (insert_subset (aux _ a.la _ a.tl a.tc a.rt) ?_)
  intro i hi
  exact mem_del_of_not_mem (mem_sdiff.mp (mem_filter.mp hi).1).1
    (fun ri => (mem_sdiff.mp (a.out_sub (mem_verts_of_mem hi ri))).2 a.rc)

theorem mn : M ⊆ N := a.msub.trans (del_subset _ _)

theorem mc : M ⊆ N \ C := insert_subset (mem_sdiff.mp a.fa).1
  (insert_subset (mem_sdiff.mp a.la).1 (del_subset _ _))

theorem xj : X ⊂ J := by
  refine ⟨filter_subset_filter _ a.circuit.sub,fun rev => ?_⟩
  exact (mem_sdiff.mp (mem_sdiff.mp a.fa).1).2
    (mem_filter.mp (rev (a.msub (mem_insert_self _ _)))).1

theorem shape : X ∪ M = J := by
  apply Subset.antisymm (union_subset a.xj.1 a.msub)
  obtain ⟨e,_,re,ar⟩ := a.ar
  intro i hi
  obtain ⟨hn,dis⟩ := mem_filter.mp hi
  by_cases ic : i ∈ C
  · exact mem_union_left _ (mem_filter.mpr ⟨ic,dis⟩)
  apply mem_union_right
  by_cases ib : i ∈ B
  · exact mem_insert_of_mem (mem_insert_of_mem ib)
  have ia : i ∈ arms N C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hn,ic⟩,ib⟩
  rw [ar] at ia
  simp only [mem_insert,mem_singleton] at ia
  rcases ia with rfl|rfl|rfl
  · exact (disjoint_left.mp dis re (mem_singleton_self _)).elim
  · simp
  simp

theorem separated : Disjoint X M := disjoint_left.mpr fun _ h i =>
  (mem_sdiff.mp (a.mc i)).2 (mem_filter.mp h).1

theorem fresh : Disjoint (verts B) (verts C) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp (a.out_sub h)).2

theorem vertices : verts X = (verts C).erase r :=
  survives_delete a.lin a.circuit.sub (fun _ => a.circuit.min_deg a.lin) _

theorem support (lost : verts N \ verts J = {r}) : verts J = verts X ∪ W := by
  have sub : verts X ⊆ verts J := verts_mono a.xj.1
  have all : W ⊆ verts J := by
    intro p hp
    obtain ⟨pn,pc⟩ := mem_sdiff.mp hp
    by_contra pj
    have pr : p ∈ ({r} : Finset α) := lost ▸ mem_sdiff.mpr ⟨pn,pj⟩
    exact pc ((mem_singleton.mp pr).symm ▸ a.rc)
  apply Subset.antisymm _ (union_subset sub all)
  intro p hp
  by_cases pc : p ∈ verts C
  · rw [a.vertices]
    exact mem_union_left _ (mem_erase.mpr ⟨fun eq => disjoint_left.mp (disjoint_verts_del _ _)
      hp (mem_singleton.mpr eq),pc⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨verts_mono (del_subset _ _) hp,pc⟩)

end PortCut
end JSP621.Score
