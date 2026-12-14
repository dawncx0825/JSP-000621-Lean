module
public import JSP621.OpenWitness
public import JSP621.ColumnClass
public import JSP621.CircuitShell

/-! An ordinary triple on the clean column works with either marked arm.
Removing one terminal from the column does not lower the rank of the
remaining five planes, by the three-point ranks of the realized witnesses. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Block Obstruction Exterior FiveFrame Five
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {i j k : ℕ} {x : α}

private theorem insert_rank {L : System α} {T Y : Finset α} (low : 3 ≤ rank L Y)
    (high : 4 ≤ rank L (Y ∪ T)) : 3 ≤ rank (insert T L) Y := by
  obtain ⟨J,s,r⟩ := rank_attained (insert T L) Y
  by_cases jt : T ∈ J
  · have sub : J.erase T ⊆ L := fun _ he =>
      (mem_insert.mp (s (mem_of_mem_erase he))).resolve_left (mem_erase.mp he).1
    have lo := high.trans (rank_le sub _)
    rw [Exterior.weight] at lo r
    have eq : support (J.erase T) ∪ (Y ∪ T) = support J ∪ Y := by
      change verts (J.erase T) ∪ (Y ∪ T) = verts J ∪ Y
      have ev := congrArg verts (insert_erase jt)
      rw [verts_insert] at ev
      rw [← ev]
      ac_rfl
    rw [eq] at lo
    have := card_erase_add_one jt
    omega
  have sub : J ⊆ L := fun _ he => (mem_insert.mp (s he)).resolve_left (fun eq => jt (eq ▸ he))
  exact low.trans ((rank_le sub _).trans r.ge)

local notation "B" => (del N (verts A))
local notation "P" => (offPair N A g)
local notation "U" => (ends N A g)
local notation "G" => (core N A g)
local notation "D" => (markedArm N A g)

variable (d : CleanColumn N A g)
include d

private theorem five_high (h : FiveHost H N A) (hj : j ∈ ({0,3} : Finset ℕ)) :
    4 ≤ rank B (P 1 ∪ P 2 ∪ P j ∪ U) := by
  have rel := (show ∀ j ∈ ({0,3} : Finset ℕ),
    ({1,2,j,4,5} : Finset ℕ) ⊆ rim ∧ ({1,2,j,4,5} : Finset ℕ).card = 5 by decide) _ hj
  have le := d.rank_lower h.gap (fun i hi => d.sing i (rel.1 hi))
  rw [rel.2] at le
  simp only [biUnion_insert,singleton_biUnion] at le
  simpa only [ends,union_assoc] using (show 4 ≤ rank B (P 1 ∪ (P 2 ∪ (P j ∪ (P 4 ∪ P 5)))) by
    exact le)

private theorem retain (h : FiveHost H N A) (hj : j ∈ ({0,3} : Finset ℕ))
    (hi : i ∈ ({4,5} : Finset ℕ)) (hk : k ∈ ({1,2} : Finset ℕ))
    (wit : {i,k} ∈ linkedPairs) (hx : x ∈ P i) : 4 ≤ rank B (P 1 ∪ P 2 ∪ P j ∪ (U).erase x) := by
  let Y := P 1 ∪ P 2 ∪ P j
  let Z := Y ∪ (U).erase x
  have ph : P i ⊆ U := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have pk : P k ⊆ Y := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact subset_union_left.trans subset_union_left
    exact subset_union_right.trans subset_union_left
  obtain ⟨_,W,wb,real⟩ := d.witness i k wit
  have sep : Disjoint (P i) (P k) := (d.away
    ((show ({1,2} : Finset ℕ) ⊆ {0,1,2,3} by decide) hk)).mono_left ph
  have tr : rank B ((P i).erase x ∪ P k) = rank B (P i ∪ P k) := by
    apply real.triple wb (union_subset_union (erase_subset _ _) (Subset.refl _))
    rw [card_union_of_disjoint (sep.mono_left (erase_subset _ _)),card_erase_of_mem hx,
      real.pair,real.symm.pair]
  have sub : (P i).erase x ∪ P k ⊆ Z ∩ (P i ∪ P k) :=
    subset_inter (union_subset ((erase_subset_erase x ph).trans subset_union_right)
      (pk.trans subset_union_left)) (union_subset_union (erase_subset _ _) (Subset.refl _))
  have cap := Exterior.rank_mono B sub
  rw [tr] at cap
  have sub2 : Y ∪ U ⊆ Z ∪ (P i ∪ P k) := by
    refine union_subset (subset_union_left.trans subset_union_left) ?_
    intro a ha
    by_cases ax : a = x
    · exact mem_union_right _ (mem_union_left _ (ax.symm ▸ hx))
    exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨ax,ha⟩))
  have lower := (d.five_high h hj).trans (Exterior.rank_mono B sub2)
  have sm := rank_submod B Z (P i ∪ P k)
  change 4 ≤ rank B Z
  omega

theorem erase_rank (h : FiveHost H N A) (hj : j ∈ ({0,3} : Finset ℕ)) (hx : x ∈ U) :
    3 ≤ rank (insert ((U).erase x) B) (P 1 ∪ P 2 ∪ P j) := by
  apply insert_rank ((d.witness 1 2 (by decide)).1.ge.trans (Exterior.rank_mono B subset_union_left))
  rcases mem_union.mp hx with a|a
  · exact d.retain h hj (by decide : 4 ∈ ({4,5} : Finset ℕ))
      (by decide : 1 ∈ ({1,2} : Finset ℕ)) (by decide) a
  exact d.retain h hj (by decide : 5 ∈ ({4,5} : Finset ℕ))
    (by decide : 2 ∈ ({1,2} : Finset ℕ)) (by decide) a

private theorem arm_old (hi : i ∈ rim) : insert (g i) (P i) ∈ N \ B := by
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp (d.single (d.sing _ hi)).2.2).1,fun he => ?_⟩
  exact disjoint_left.mp (mem_filter.mp he).2 (mem_insert_self _ _) (d.point hi).1

theorem exterior_low (deg4 : ∀ x ∈ verts N, x ∉ verts A → deg N x ≤ 4)
    (hx : x ∈ U) : deg B x ≤ 3 := by
  have xt := d.ends_sub hx
  have xn := verts_mono (del_subset N (verts A)) xt
  have lim := deg4 _ xn (disjoint_right.mp (exterior_disjoint N A) xt)
  have arm : x ∈ verts (N \ B) := by
    rcases mem_union.mp hx with h|h
    · exact mem_verts_of_mem (d.arm_old (by decide : 4 ∈ rim)) (mem_insert_of_mem h)
    exact mem_verts_of_mem (d.arm_old (by decide : 5 ∈ rim)) (mem_insert_of_mem h)
  have := one_le_deg arm
  have := split_degree (del_subset N (verts A)) x
  omega

theorem triple (h : FiveHost H N A) (deg4 : ∀ x ∈ verts N, x ∉ verts A → deg N x ≤ 4)
    (no : ∀ e ∈ B, (e ∩ U).card ≤ 1) :
    ∃ X ⊆ U, X.card = 3 ∧ ClassQ (insert X B) ∧
      ∀ i ∈ ({0,3} : Finset ℕ), ClassQ (insert X ((G).erase (D i))) := by
  have high : rank B U = 4 := le_antisymm (by
    have le := rank_card B U
    rw [d.ends_card] at le
    exact le) d.high45
  have four : FourSet B U := ⟨d.exterior_class,d.ends_card,high,no,fun _ hx => d.exterior_low deg4 hx⟩
  obtain ⟨W,wb,w⟩ := (d.witness 4 1 (by decide)).2
  have np : ∀ e ∈ B, ¬ P 1 ⊆ e := by
    intro e he s
    obtain ⟨en,eb⟩ := mem_sdiff.mp (d.arm_old (by decide : 1 ∈ rim))
    have le := d.lin.linear _ en _ (del_subset N _ he) (fun eq => eb (eq.symm ▸ he))
    have := (card_le_card (subset_inter (subset_insert _ _) s)).trans le
    rw [w.symm.pair] at this
    omega
  obtain ⟨x,hx,cl⟩ := four.existing w wb subset_union_left np
  refine ⟨(U).erase x,erase_subset _ _,by rw [card_erase_of_mem hx,d.ends_card],cl,?_⟩
  intro i hi
  obtain ⟨j,hj,ne⟩ := (show ∀ i ∈ ({0,3} : Finset ℕ), ∃ j ∈ ({0,3} : Finset ℕ), j ≠ i
    by decide) i hi
  simpa only [singleton_union] using d.ordinary_plus h (W:={(U).erase x}) hi
    (by rw [singleton_union];exact cl) (by rw [verts_singleton];exact erase_subset _ _)
    (by rw [singleton_union];exact d.erase_rank h hj hx) hj ne

end JSP621.Score.CleanColumn
