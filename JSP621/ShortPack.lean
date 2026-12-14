module
public import JSP621.ShortOld
public import JSP621.ShortSide

/-! Saturation of the shortened-edge budget. The removed links have
to spend every position outside the unique block on the new leaf. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K S : System α}
  {x y t u v w r s : α} {f l : Finset α} {P : Finset (Occ α)} {b : Occ α}

theorem Short.old_pack (a : Short H G f l x y t u v w r s)
    (rob : Robust H) (hk : K ⊆ shortModel G t u v w)
    (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S)
    (hp : Family S S P) (no : ∀ b ∈ P, ({t,u,v} : Finset α) ∉ b.1) :
    let B := P.biUnion Prod.snd
    let J := G.erase {u,v,w} \ K
    amount S P ≤ bill J w r B + hitCost s B ∧
      (u ∉ B → v ∉ B → amount S P ≤ bill J w r B) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp [amount,total,bill,hitCost,positions]
  | @insert b P n ih =>
    have bs := hp.1 b (mem_insert_self _ _)
    have each := a.old_cost rob hk hs tk bs (no _ (mem_insert_self _ _))
    have fam : Family S S P :=
      ⟨fun _ h => hp.1 _ (mem_insert_of_mem h),hp.2.subset (coe_subset.mpr (subset_insert _ _))⟩
    have prev := ih fam (fun _ h => no _ (mem_insert_of_mem h))
    have dj : Disjoint b.2 (P.biUnion Prod.snd) := by
      apply disjoint_left.mpr
      intro z hz hm
      obtain ⟨d,hd,zd⟩ := mem_biUnion.mp hm
      exact disjoint_left.mp (hp.2 (mem_insert_self b P)
        (mem_insert_of_mem hd) (fun eq => n (eq.symm ▸ hd))) hz zd
    have eq : amount S (insert b P) = score S b.1 b.2 + amount S P := by
      unfold amount total;rw [sum_insert n]
    dsimp only at prev ⊢
    rw [biUnion_insert,bill_union _ _ _ dj,hit_union dj,eq]
    refine ⟨by omega,fun hu hv => ?_⟩
    have := each.2 (fun h => hu (mem_union_left _ h)) (fun h => hv (mem_union_left _ h))
    have := prev.2 (fun h => hu (mem_union_right _ h)) (fun h => hv (mem_union_right _ h))
    omega

theorem Short.balance (a : Short H G f l x y t u v w r s)
    (h : FirstQ H) (z : Blank H) (hk : K ⊆ shortModel G t u v w)
    (ck : Critical K) (et : tau K = tau (shortModel G t u v w))
    (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S)
    (hp : Family S S P) (no : ∀ b ∈ P, ({t,u,v} : Finset α) ∉ b.1) :
    let B := P.biUnion Prod.snd
    let W := sideVerts K S ∪ B
    let J := G.erase {u,v,w} \ K
    4 ≤ 2 * value unitCost S - (amount S P : ℤ) + 1 ∧
    (u ∉ B → v ∉ B → 2 * value unitCost S ≤ 4 + (amount S P : ℤ) →
      2 * value unitCost S = 4 + (amount S P : ℤ) ∧ w ∈ W ∧ r ∈ W ∧ verts J ⊆ W) := by
  let B := P.biUnion Prod.snd
  let W := sideVerts K S ∪ B
  let J := G.erase {u,v,w} \ K
  have sc := a.side h z hk ck hs tk
  have sb := a.side_bill K (a.side_verts hk hs tk)
  have low := mark_reduction_gain unitCost (fun _ _ => le_rfl) hk et
    (show G.erase {u,v,w} ⊆ shortModel G t u v w from subset_insert _ _)
  have old := a.old_pack (h.three_contacts z) hk hs tk hp no
  have sub : B ⊆ verts S := biUnion_subset_iff_forall_subset.mpr fun _ hb => (hp.1 _ hb).support
  have dis := (side_disjoint hs).mono_right sub
  have bl : bill J w r W = bill J w r (sideVerts K S) + bill J w r B := bill_union _ _ _ dis
  have ⟨bound,sat⟩ := bill_bound (J := J) (fun _ he =>
    (h.cl.1.1.card3 _ (a.term.sub.2.2 (mem_of_mem_erase (mem_sdiff.mp he).1))).le) w r W
  have := a.val
  have := hit_le s B
  change amount S P ≤ bill J w r B + hitCost s B ∧
    (u ∉ B → v ∉ B → amount S P ≤ bill J w r B) at old
  unfold J at *
  refine ⟨by omega,fun nu nv bd => ?_⟩
  have := old.2 nu nv
  exact ⟨by omega,sat (by omega)⟩

end JSP621.Score
