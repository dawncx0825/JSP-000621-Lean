module
public import JSP621.PortBudget

/-! Keep the two outside arms separate in §9.3. In a critical
two-arm exterior there is a leaf at each port. A scored block cannot
use either port internally and can only be charged to the third arm. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C : System α} {f l : Finset α} {r s t : α}

theorem connected_side {A D J : System α} (cf : CutFree J)
    (part : A ∪ D = J) (ds : Disjoint A D) (na : A.Nonempty)
    (small : (verts A ∩ verts D).card ≤ 2) : Connected A := by
  refine ⟨na,?_⟩
  intro U V nu nv dis eq
  by_contra! bad
  have sep := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (show (verts U ∩ verts V).card = 0 by omega))
  have two : ∀ P Q : System α, P.Nonempty → Q.Nonempty → Disjoint P Q →
      P ∪ Q = A → Disjoint (verts P) (verts Q) → 2 ≤ (verts P ∩ verts D).card := by
    intro P Q np nq d e s
    have pa : P ⊆ A := e ▸ subset_union_left
    have a := cf.2 P (Q ∪ D) np (nq.mono subset_union_left)
      (disjoint_union_right.mpr ⟨d,ds.mono_left pa⟩) (by rw [←union_assoc,e,part])
    rw [verts_union,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp s,empty_union] at a
    exact a
  have := two U V nu nv dis eq sep
  have := two V U nv nu dis.symm ((union_comm ..).trans eq) sep.symm
  rw [←eq,verts_union,union_inter_distrib_right,card_union_of_disjoint
    (sep.mono inter_subset_left inter_subset_left)] at small
  omega

namespace PortCut
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
variable (a : PortCut N C r s t f l)
include a

theorem vertsM : verts M ⊆ ({s,t} : Finset α) ∪ W := by
  rw [verts_insert,verts_insert]
  intro z hz
  rcases mem_union.mp hz with h|h
  · by_cases e : z = s
    · exact mem_union_left _ (by simp [e])
    exact mem_union_right _ (a.sides (mem_union_left _ (mem_erase.mpr ⟨e,h⟩)))
  rcases mem_union.mp h with h|h
  · by_cases e : z = t
    · exact mem_union_left _ (by simp [e])
    exact mem_union_right _ (a.sides (mem_union_right _ (mem_erase.mpr ⟨e,h⟩)))
  exact mem_union_right _ (a.out_sub h)

theorem connected (cf : CutFree J) : Connected M := by
  apply connected_side cf ((union_comm ..).trans a.shape) a.separated.symm
    ⟨f,mem_insert_self _ _⟩
  have sub : verts M ∩ verts X ⊆ {s,t} := by
    intro x hx
    obtain ⟨xm,xx⟩ := mem_inter.mp hx
    exact (mem_union.mp (a.vertsM xm)).resolve_right fun h =>
      (mem_sdiff.mp h).2 (verts_mono (del_subset _ _) xx)
  exact (card_le_card sub).trans (card_pair a.st).le

theorem unique_s : ∀ e ∈ M, s ∈ e → e = f := by
  intro e he se
  rcases mem_insert.mp he with h|h
  · exact h
  rcases mem_insert.mp h with rfl|h
  · exact ((mem_sdiff.mp (a.off a.la a.tl a.tc (mem_erase.mpr ⟨a.st,se⟩))).2 a.sc).elim
  exact (disjoint_left.mp a.fresh (mem_verts_of_mem h se) a.sc).elim

theorem flip : PortCut N C r t s l f :=
  ⟨a.toCubicShell,a.rt,a.rs,a.st.symm,by rw [a.all,pair_comm s t],a.la,a.fa,a.tl,a.sf⟩

theorem leaves : ∀ x ∈ ({s,t} : Finset α), deg M x ≤ 1 := by
  intro x hx
  have u : ∀ e ∈ M, t ∈ e → e = l := by rw [insert_comm];exact a.flip.unique_s
  apply card_le_one.mpr
  intro e he g hg
  obtain ⟨em,xe⟩ := mem_filter.mp he
  obtain ⟨gm,xg⟩ := mem_filter.mp hg
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact (a.unique_s e em xe).trans (a.unique_s g gm xg).symm
  exact (u e em xe).trans (u g gm xg).symm

theorem small_score (rob : Robust N) {Q : Finset (Occ α)} (hq : Maximizing M M Q) :
    amount M Q ≤ 1 := by
  let D := fun b : Occ α => positions (N \ M) b.2
  have pay : ∀ b ∈ Q, score M b.1 b.2 + 1 ≤ (D b).card := by
    intro b hb
    have vb := hq.1.1 b hb
    have hi := rob b ⟨vb.1.trans a.mn,vb.1.trans a.mn,vb.2.2⟩
    rw [positions_add a.mn vb.1] at hi
    have pos := hq.2.1 b hb
    unfold score at pos ⊢
    unfold D
    omega
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ←card_biUnion (disjoint_positions (N \ M) hq.1.2)] at agg
  have sub : Q.biUnion D ⊆ positions (N \ M) W := by
    intro p hp
    obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    obtain ⟨xe,xb⟩ := mem_inter.mp hx
    have vb := hq.1.1 b hb
    have high := vb.degree xb
    have out := (mem_union.mp (a.vertsM (vb.support xb))).resolve_left fun h =>
      high.not_gt (Nat.lt_succ_of_le (a.leaves _ h))
    exact mem_sigma.mpr ⟨he,mem_inter.mpr ⟨xe,out⟩⟩
  have bound : amount M Q + Q.card ≤ 2 := agg.trans ((card_le_card sub).trans a.arm_gap.1)
  have : amount M Q ≤ 2 * Q.card := total_le_twice M Q Prod.fst Prod.snd
  omega

theorem outer_bound (first : FirstQ H) (rob : Robust N) (sm : size N < size H)
    (cl : ClassQ J) (cf : CutFree J) (cr : Critical M) (cost : tau M = tau B + 1) :
    ambient B W ≤ 0 := by
  obtain ⟨Q,hq⟩ := exists_maximizing M M
  have core := first.smaller M (cl.sub a.msub) ((size_sub a.mn).trans_lt sm)
    M (Subset.refl _) cr (a.connected cf) Q hq
  have bad := leaf_not_compatible (show f ∈ M from mem_insert_self _ _) a.sf
    (a.lin.card3 _ (a.mn (mem_insert_self _ _))) a.unique_s
  have n := (card_le_card a.vertsM).trans (card_union_le _ _)
  rw [card_pair a.st] at n
  have val := core.1.resolve_right (fun k => bad k.2.2)
  have small := a.small_score rob hq
  unfold excess at val
  rw [ordinary_value,a.mcard] at val
  unfold ambient
  omega

end PortCut
end JSP621.Score
