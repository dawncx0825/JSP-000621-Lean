module
public import JSP621.MarkPair
public import JSP621.ExteriorLower

/-! Add a binary requirement on two unavailable exterior points.
The requirement itself pays for one restored incidence at each point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N B S K : System α} {f U : Finset α}

structure PairCut (N B : System α) (U f : Finset α) : Prop where
  lin : IsL3 N
  co : Connected N
  cr : Critical N
  sub : B ⊆ N
  strict : B ⊂ N
  cl : ClassQ B
  vb : verts B ⊆ U
  nf : f.card = 2
  fu : f ⊆ U
  paid : f ⊆ verts (N \ B)
  few : (positions (N \ B) U).card ≤ 3
  off : ∀ T, IsTauSet B T → Disjoint f T
  lower : -3 ≤ ambient B U

namespace PairCut
variable (d : PairCut N B U f)
include d

theorem fresh : f ∉ N := by
  intro fn
  have := d.nf
  have := d.lin.card3 _ fn
  omega

theorem nonempty : ∀ e ∈ insert f B, e.Nonempty := by
  intro e he
  rcases mem_insert.mp he with rfl|eb
  · exact card_pos.mp (by rw [d.nf];decide)
  exact d.cl.1.edges_nonempty _ eb

theorem positive (s : K ⊆ insert f B) (eq : tau K = tau (insert f B)) :
    f ∈ K ∧ 4 + 2*((B \ K).card : ℤ) ≤ value unitCost K := by
  have le : tau B < tau (insert f B) := by
    obtain ⟨T,ht,_⟩ := exists_tauSet d.nonempty
    have tr : IsTransversal B T := fun _ he => ht.1 _ (mem_insert_of_mem he)
    have low := tau_le_card tr
    have := ht.2
    by_contra! no
    obtain ⟨x,hx⟩ := ht.1 f (mem_insert_self _ _)
    exact disjoint_left.mp (d.off T ⟨tr,by omega⟩) (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have fk : f ∈ K := by
    by_contra nf
    have sub : K ⊆ B := fun _ he => (mem_insert.mp (s he)).resolve_left (fun q => nf (q ▸ he))
    exact (le.not_ge (eq ▸ tau_mono d.cl.1.edges_nonempty sub))
  have fk' : K \ B = {f} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr
      ⟨fk,fun fb => d.fresh (d.sub fb)⟩))
    intro e he
    obtain ⟨ek,eb⟩ := mem_sdiff.mp he
    exact mem_singleton.mpr ((mem_insert.mp (s ek)).resolve_right eb)
  have small : verts K ⊆ U := by
    apply (verts_mono s).trans
    rw [verts_insert]
    exact union_subset d.fu d.vb
  have := card_le_card small
  have cnt := card_sdiff_add_card_inter K B
  rw [fk',card_singleton,inter_comm] at cnt
  have := card_sdiff_add_card_inter B K
  have bound := d.lower
  unfold ambient at bound
  rw [ordinary_value]
  exact ⟨fk,by omega⟩

theorem net (rob : Robust N) (s : S ⊆ insert f B) (fs : f ∈ S)
    {Q : Finset (Occ α)} (hq : Family (S.erase f) S Q) :
    3 * amount S Q + 4 ≤ 2 * (incidences N S).card := by
  have so : S.erase f ⊆ B := fun _ he => (mem_insert.mp (s (mem_of_mem_erase he))).resolve_left
    (mem_erase.mp he).1
  have sn := so.trans d.sub
  have old : N \ S.erase f = N \ S := by
    ext e
    have no : e ∈ N → e ≠ f := fun h q => d.fresh (q ▸ h)
    simp only [mem_sdiff,mem_erase]
    tauto
  have new : S \ S.erase f = {f} := by ext; simp;grind
  have le : ∀ x, deg ({f} : System α) x ≤ deg (N \ S) x := by
    intro x
    by_cases xf : x ∈ f
    · rw [deg,filter_singleton,ite_eq_left xf,card_singleton,←old]
      exact one_le_deg (verts_mono (sdiff_subset_sdiff (Subset.refl _) so) (d.paid xf))
    simp [deg,filter_singleton,xf]
  let w := fun x => deg (N \ S) x - deg ({f} : System α) x
  have sum (X : Finset α) : (positions (N \ S) X).card =
      (positions {f} X).card + ∑ x ∈ X, w x := by
    rw [incidence_degree,incidence_degree,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold w;have := le x;omega
  have pay : ∀ a ∈ Q, 3 * score S a.1 a.2 ≤ 2 * ∑ x ∈ a.2, w x := by
    intro a ha
    have va := hq.1 a ha
    have an := va.1.trans sn
    have high := rob a ⟨an,an,va.2.2⟩
    rw [positions_add sn va.1,old,sum] at high
    rw [score,positions_add (show S.erase f ⊆ S from erase_subset _ _) va.1,new]
    omega
  have total := sum_le_sum pay
  rw [← mul_sum,← mul_sum,← sum_biUnion hq.2] at total
  have sub : Q.biUnion Prod.snd ⊆ verts S := by
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact (hq.1 _ ha).support xa
  have max := sum_le_sum_of_subset (f:=w) sub
  have pair : (positions {f} (verts S)).card = 2 := by
    rw [positions,card_sigma,sum_singleton,inter_eq_left.mpr
      (show f ⊆ verts S from fun _ h => mem_verts_of_mem fs h),d.nf]
  change 3 * amount S Q ≤ 2 * ∑ x ∈ Q.biUnion Prod.snd, w x at total
  rw [incidences,sum,pair]
  omega

end PairCut
end JSP621.Score
