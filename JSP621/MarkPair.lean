module
public import JSP621.MarkKeep
public import JSP621.PadPair

/-! Binary requirement with at most one other reserved triple. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {M K O : System α} {f : Finset α}

theorem FirstQ.marked_pair (first : FirstQ M) (sub : O ⊆ K) (cl : ClassQ O)
    (cr : Critical K) (co : Connected K) (hf : f ∈ K \ O) (sz : f.card = 2)
    (small : (K \ O).card ≤ 2)
    (other : ∀ e ∈ K \ O, e ≠ f → e.card = 3 ∧
      ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ O, ¬ J ⊆ g)
    (sm : size K + 6 < size M)
    (pool : ∃ V : Finset α, 4 ≤ V.card ∧ Disjoint V (verts K)) :
    ∃ Q, Family O K Q ∧ gap K Q ≤ 2 * (K \ O).card + 4 := by
  obtain ⟨V,nv,dis⟩ := pool
  obtain ⟨t,tv⟩ := card_pos.mp (show 0 < V.card by omega)
  have fresh := disjoint_left.mp dis tv
  let F := insert t f
  let L := insert F (K.erase f)
  let B := insert F O
  obtain ⟨d,n,v,vl,r,dt,lim⟩ := pad_pair sub cl cr co hf sz small other fresh
  change Markable L B at d
  change size L = size K + 1 at n
  change value unitCost L = value unitCost K - 2 at v
  change (L \ B).card + 1 = (K \ O).card at r
  have tl : ∃ X : Finset α, 3 ≤ X.card ∧ Disjoint X (verts L) := by
    refine ⟨V.erase t,by have := card_erase_add_one tv;omega,?_⟩
    unfold L F
    rw [vl]
    exact disjoint_insert_right.mpr ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩
  have tf : t ∈ F := mem_insert_self _ _
  have nk : F ∉ K := fun h => fresh (mem_verts_of_mem h tf)
  obtain ⟨Q,hq,g⟩ := first.marked_leaf d (show F ∈ B from mem_insert_self _ _) tf dt lim
    (by omega) (by omega) tl
  have er : B.erase F = O := erase_insert (fun h => nk (sub h))
  rw [er] at hq
  have fam : Family O K Q := ⟨fun a ha =>
    ⟨(hq.1 _ ha).1,(hq.1 _ ha).1.trans sub,(hq.1 _ ha).2.2⟩,hq.2⟩
  have og : O ⊆ K.erase f := fun _ he =>
    mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hf).2 (eq ▸ he),sub he⟩
  have le : ∀ x, deg ({f} : System α) x ≤ deg ({F} : System α) x := by
    intro x
    by_cases hx : x ∈ f
    · have xf : x ∈ F := mem_insert_of_mem hx
      simp [deg,filter_singleton,hx,xf]
    simp [deg,filter_singleton,hx]
  have agg : amount L Q ≤ amount K Q := by
    apply sum_le_sum
    intro a ha
    have comp := restore_degree (S := {f}) (R := {F}) (G := K.erase f) (a := a)
      (disjoint_singleton_left.mpr (notMem_erase _ _))
      (disjoint_singleton_left.mpr (fun h => nk (mem_of_mem_erase h))) le
      ((hq.1 _ ha).1.trans og)
    rw [singleton_union,singleton_union,insert_erase (mem_sdiff.mp hf).1] at comp
    exact comp
  exact ⟨Q,fam,by unfold gap excess at g ⊢;omega⟩
end JSP621.Score
