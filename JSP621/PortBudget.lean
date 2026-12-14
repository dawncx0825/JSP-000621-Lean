module
public import JSP621.CircuitArms

/-! Port deletion leaves a tight subcubic system of value at most one.
The pair of retained arms only exposes the two outside points on
the omitted arm. -/
@[expose] public section
namespace JSP621.Score.PortCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C : System α} {f l : Finset α} {r s t : α}
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
variable (a : PortCut N C r s t f l)
include a

theorem subcubic : ∀ x ∈ verts X, deg X x ≤ 3 := fun x hx =>
  (E757.deg_mono (a.xj.1.trans (del_subset _ _)) x).trans
    (a.cubic x (verts_mono (del_subset _ _) hx)).le

theorem tight : (verts X).card = (X).card + 2 := by
  have d := (a.degrees (show r ∈ ports N C by rw [a.all];simp)).1
  have := card_eq_card_del_add_deg C r
  have := a.gap
  rw [a.vertices,card_erase_of_mem a.rc]
  omega

theorem xvalue (first : FirstQ H) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sz : size N ≤ size H) (cl : ClassQ J)
    (cj : Critical J) (dj : Connected J) : value unitCost X ≤ 1 := by
  have classX := cl.sub a.xj.1
  have pos : (incidences N X).card ≤ 6 := by
    unfold incidences
    rw [incidence_degree]
    have aux : (∑ x ∈ verts X, deg X x) + (∑ x ∈ verts X, deg (N \ X) x) =
        ∑ _x ∈ verts X, 3 := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      rw [←split_degree (a.xj.1.trans (del_subset _ _)),a.cubic _ (verts_mono (del_subset _ _) hx)]
    rw [sum_deg_eq classX.1.1,sum_const,smul_eq_mul,a.tight] at aux
    omega
  have lk : links J X ⊆ {f,l} := by
    intro e he
    obtain ⟨h,x,hx⟩ := mem_filter.mp he
    obtain ⟨ej,ex⟩ := mem_sdiff.mp h
    rw [←a.shape] at ej
    have em := (mem_union.mp ej).resolve_left ex
    simp only [mem_insert] at em
    rcases em with rfl|rfl|eb
    · simp
    · simp
    exact (disjoint_left.mp a.fresh (mem_verts_of_mem eb (mem_inter.mp hx).1)
      (verts_mono (del_subset _ _) (mem_inter.mp hx).2)).elim
  have le := card_le_card lk
  rw [card_pair a.fl] at le
  by_contra! heavy
  exact exterior_tight first a.lin cr co rob sz classX a.xj (del_subset _ _) cj dj pos le
    a.tight a.subcubic (by omega)

theorem arm_gap : (positions (N \ M) W).card ≤ 2 ∧ (links N B \ {f,l}).card ≤ 1 := by
  obtain ⟨e,ae,re,ar⟩ := a.ar
  have off : ∀ i ∈ N \ M, ∀ x ∈ i, x ∈ W → i = e := by
    intro i hi x xi xw
    obtain ⟨hn,nm⟩ := mem_sdiff.mp hi
    have ia : i ∈ arms N C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hn,
      fun hc => (mem_sdiff.mp xw).2 (mem_verts_of_mem hc xi)⟩,
      fun h => nm (mem_insert_of_mem (mem_insert_of_mem h))⟩
    rw [ar] at ia
    simp only [mem_insert,mem_singleton] at ia
    simp only [mem_insert] at nm
    tauto
  constructor
  · have sub : positions (N \ M) W ⊆ positions {e} (e.erase r) := by
      intro p hp
      obtain ⟨he,hi⟩ := mem_sigma.mp hp
      obtain ⟨xe,xw⟩ := mem_inter.mp hi
      have eq := off _ he _ xe xw
      rw [eq] at xe
      exact mem_sigma.mpr ⟨mem_singleton.mpr eq,mem_inter.mpr
        ⟨eq.symm ▸ xe,mem_erase.mpr ⟨fun h => (mem_sdiff.mp xw).2 (h.symm ▸ a.rc),xe⟩⟩⟩
    have le := card_le_card sub
    unfold positions at le
    rw [card_sigma,card_sigma,sum_singleton,inter_eq_right.mpr (erase_subset _ _),
      card_erase_of_mem re,a.lin.card3 _ (mem_sdiff.mp (mem_sdiff.mp ae).1).1] at le
    simpa only [positions,card_sigma] using le
  have sub : links N B \ {f,l} ⊆ {e} := by
    intro i hi
    obtain ⟨h,ne⟩ := mem_sdiff.mp hi
    obtain ⟨h,x,hx⟩ := mem_filter.mp h
    obtain ⟨hn,nb⟩ := mem_sdiff.mp h
    have nm : i ∉ M := by
      simp only [mem_insert,mem_singleton] at ne ⊢
      tauto
    exact mem_singleton.mpr (off _ (mem_sdiff.mpr ⟨hn,nm⟩) _
      (mem_inter.mp hx).1 (a.out_sub (mem_inter.mp hx).2))
  exact (card_le_card sub).trans (card_singleton _).le

theorem mcard : (M).card = (B).card + 2 := by
  rw [card_insert_of_notMem (show f ∉ insert l B by
    simp [a.fl,(mem_sdiff.mp a.fa).2]),card_insert_of_notMem (mem_sdiff.mp a.la).2]

theorem totals (val : value unitCost J = 2) (lost : verts N \ verts J = {r})
    (cost : tau J = tau X + tau B + 1) :
    value unitCost X + ambient B W = -3 := by
  have n := congrArg Finset.card (a.support lost)
  have dis : Disjoint (verts X) W := disjoint_left.mpr fun _ hx hw =>
    (mem_sdiff.mp hw).2 (verts_mono (del_subset _ _) hx)
  rw [card_union_of_disjoint dis] at n
  have m := congrArg Finset.card a.shape
  rw [card_union_of_disjoint a.separated,a.mcard] at m
  rw [ordinary_value] at val ⊢
  unfold ambient
  omega
end JSP621.Score.PortCut
