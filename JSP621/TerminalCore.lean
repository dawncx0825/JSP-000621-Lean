module
public import JSP621.Terminal

/-! Exact support and potential in the value-two leaf branch. In
particular no isolated vertex has to be charged at the interface. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G : System α} {x y t : α} {f l : Finset α}

theorem Terminal.sub (a : Terminal H G f l x y t) :
    f ∈ H ∧ l ∈ H ∧ G ⊆ H := by
  rw [a.shape]
  exact ⟨mem_insert_of_mem (mem_insert_self _ _),mem_insert_of_mem
    (mem_insert_of_mem (mem_insert_self _ _)),fun _ h =>
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))⟩

theorem Terminal.nonempty (a : Terminal H G f l x y t) (ha : InA H)
    (eq : value unitCost H = 2) : G.Nonempty := by
  have d := a.data
  have neq : f ≠ l := by
    intro e
    have h := d.first
    rw [e,d.second] at h
    exact d.xy (singleton_injective h.symm)
  have v := ha.1.linear _ a.sub.1 _ a.sub.2.1 neq
  have vf := ha.1.card3 _ a.sub.1
  have vl := ha.1.card3 _ a.sub.2.1
  have sub : insert t (f ∪ l) ⊆ verts H :=
    insert_subset (a.support (by simp)) (union_subset
      (fun _ h => mem_verts_of_mem a.sub.1 h) (fun _ h => mem_verts_of_mem a.sub.2.1 h))
  have nt : t ∉ f ∪ l := by
    intro hm
    rcases mem_union.mp hm with ht|ht
    · exact d.tx (mem_singleton.mp (d.first ▸ mem_inter.mpr ⟨ht,by simp⟩))
    exact d.ty (mem_singleton.mp (d.second ▸ mem_inter.mpr ⟨ht,by simp⟩))
  have le := card_le_card sub
  rw [card_insert_of_notMem nt] at le
  have := card_union_add_card_inter f l
  have m := a.edge_count
  have c := a.cost
  by_contra! empty
  rw [empty,tau_empty] at c
  rw [empty,card_empty] at m
  rw [ordinary_value] at eq
  omega

private theorem full_arm (ha : InA (insert f G)) (r : Critical (insert f G))
    (c : Connected (insert f G)) (ng : G.Nonempty) (hx : x ∈ f) (nx : x ∉ verts G) :
    f.erase x ⊆ verts G := by
  have cut := r.cutFree ha.edges_nonempty c
  have nf : f ∉ G := fun hm => nx (mem_verts_of_mem hm hx)
  have h := cut.2 {f} G (singleton_nonempty _) ng (by simp [nf]) (by simp)
  rw [verts_singleton] at h
  have sub : f ∩ verts G ⊆ f.erase x := by
    intro w hw
    exact mem_erase.mpr ⟨fun he => nx (he ▸ (mem_inter.mp hw).2),(mem_inter.mp hw).1⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem hx,ha.1.card3 _ (mem_insert_self _ _)]; exact h)
  exact eq.symm.subset.trans inter_subset_right

def terminals (f l : Finset α) (x y : α) := f.erase x ∪ l.erase y

theorem Terminal.exterior (a : Terminal H G f l x y t) (ha : InA H)
    (eq : value unitCost H = 2) :
    Connected G ∧ verts H = {t,x,y} ∪ verts G ∧ value unitCost G = -4 ∧
      terminals f l x y ⊆ verts G ∧ 3 ≤ (terminals f l x y).card ∧
      (terminals f l x y).card ≤ 4 ∧ ∀ w ∈ terminals f l x y, ¬ Available G w := by
  have d := a.data
  have ng := a.nonempty ha eq
  have nx : x ∉ verts G := fun h => disjoint_left.mp d.fresh h (by simp)
  have ny : y ∉ verts G := fun h => disjoint_left.mp d.fresh h (by simp)
  have af := ha.mono (insert_subset a.sub.1 a.sub.2.2)
  have al := ha.mono (insert_subset a.sub.2.1 a.sub.2.2)
  have sf := full_arm af a.left.1 a.left.2.1 ng d.xf nx
  have sl := full_arm al a.right.1 a.right.2.1 ng d.yl ny
  have con : Connected G := by
    refine ⟨ng,?_⟩
    intro A B hA hB hd hu
    by_contra! small
    have hv := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (by omega : (verts A ∩ verts B).card ≤ 0)))
    have nf : f ∉ A ∪ B := fun hm => nx (mem_verts_of_mem (hu ▸ hm) d.xf)
    exact (a.left.1.cutFree af.edges_nonempty a.left.2.1).no_single_bridge af hA hB
      hd hv nf (by rw [hu])
  have support : verts H = {t,x,y} ∪ verts G := by
    refine Subset.antisymm ?_ a.support
    rw [a.shape,Leaf.swap,verts_insert,verts_insert,verts_insert]
    refine union_subset subset_union_left (union_subset ?_ (union_subset ?_ subset_union_right))
    · intro w hw
      by_cases h : w = x
      · simp [h]
      exact mem_union_right _ (sf (mem_erase.mpr ⟨h,hw⟩))
    intro w hw
    by_cases h : w = y
    · simp [h]
    exact mem_union_right _ (sl (mem_erase.mpr ⟨h,hw⟩))
  have val : value unitCost G = -4 := by
    have m := a.edge_count
    have c := a.cost
    have v := congrArg Finset.card support
    rw [card_union_of_disjoint d.fresh.symm] at v
    have tri := ha.1.card3 {t,x,y} (by rw [a.shape];exact mem_insert_self _ _)
    rw [ordinary_value] at eq ⊢
    omega
  have ne : f ≠ l := by
    intro e
    have h := d.first
    rw [e,d.second] at h
    exact d.xy (singleton_injective h.symm)
  have hi := (card_le_card (inter_subset_inter (erase_subset x f) (erase_subset y l))).trans
    (ha.1.linear _ a.sub.1 _ a.sub.2.1 ne)
  have cnt := card_union_add_card_inter (f.erase x) (l.erase y)
  rw [card_erase_of_mem d.xf,card_erase_of_mem d.yl,ha.1.card3 _ a.sub.1,
    ha.1.card3 _ a.sub.2.1] at cnt
  unfold terminals
  exact ⟨con,support,val,union_subset sf sl,by omega,by omega,fun w hw =>
    d.miss w (union_subset_union (erase_subset _ _) (erase_subset _ _) hw)⟩
end JSP621.Score
