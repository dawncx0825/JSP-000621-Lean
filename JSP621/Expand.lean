module
public import JSP621.LocalRobust

/-! Center an expansion at an arbitrary one of three terminals.
The original leaf labels are reused, so no larger ambient type is
necessary. The comparison uses equal size, never strict induction. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G : System α} {f l : Finset α}
  {x y t c u v : α}

def expansion (G : System α) (x y t c u v : α) : System α :=
  Leaf.swap G {x,c,u} {y,c,v} x y t

structure Centered (H G : System α) (x y t c u v : α) : Prop where
  cu : c ≠ u
  cv : c ≠ v
  uv : u ≠ v
  data : Leaf.Data G {x,c,u} {y,c,v} x y t
  base : TerminalTriple H G {c,u,v}
  co : Connected G

namespace Centered
variable (d : Centered H G x y t c u v)
include d

theorem inside : ({c,u,v} : Finset α) ⊆ verts G := by
  rw [← d.base.support]
  exact fun _ h => mem_verts_of_mem (mem_insert_self _ _) h

theorem closed : ClassQ (expansion G x y t c u v) := by
  apply d.data.class_swap
  let F : Finset α := {x,c,u}
  let J : Finset α := {y,c,v}
  have nx : x ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have ny : y ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have cf := d.inside (mem_insert_self _ _)
  have uf := d.inside (show u ∈ ({c,u,v} : Finset α) by simp)
  have vf := d.inside (show v ∈ ({c,u,v} : Finset α) by simp)
  have xc : x ≠ c := fun eq => nx (eq ▸ cf)
  have xu : x ≠ u := fun eq => nx (eq ▸ uf)
  have xv : x ≠ v := fun eq => nx (eq ▸ vf)
  have yc : y ≠ c := fun eq => ny (eq ▸ cf)
  have yu : y ≠ u := fun eq => ny (eq ▸ uf)
  have yv : y ≠ v := fun eq => ny (eq ▸ vf)
  have lin : ∀ e ∈ G, (e ∩ ({c,u,v} : Finset α)).card ≤ 1 :=
    fun _ he => d.base.linear.linear _ (mem_insert_of_mem he) _ (mem_insert_self _ _)
      (fun eq => d.base.new (eq ▸ he))
  have first : ClassQ (insert J G) := by
    apply d.base.old.add_leaf ny (show y ∈ J by simp [J]) (by simp [J,yc,yv,d.cv])
    intro e he
    have ne : y ∉ e := fun h => ny (mem_verts_of_mem he h)
    apply le_trans (card_le_card ?_) (lin e he)
    intro p hp
    simp only [J,mem_inter,mem_insert,mem_singleton] at *
    grind
  apply first.add_leaf (show x ∉ verts (insert J G) by simp [verts_insert,J,nx,d.data.xy,xc,xv])
    (by simp) (by simp [xc,xu,d.cu])
  intro e he
  rcases mem_insert.mp he with rfl|he
  · have xy := d.data.xy
    have uv := d.uv
    apply card_le_one.mpr
    intro i hi j hj
    simp only [J,mem_inter,mem_insert,mem_singleton] at hi hj
    grind
  have ne : x ∉ e := fun h => nx (mem_verts_of_mem he h)
  apply le_trans (card_le_card ?_) (lin e he)
  intro p hp
  simp only [mem_inter,mem_insert,mem_singleton] at hp ⊢
  grind

theorem connected : Connected (expansion G x y t c u v) := by
  have cg := d.inside (mem_insert_self _ _)
  have one : ncomp G = 1 := by
    rw [ncomp_eq_card_comps,comps_eq_singleton d.co d.base.old.1,card_singleton]
  have a := ncomp_insert_of_meets (f := ({y,c,v} : Finset α)) one
    ⟨c,mem_inter.mpr ⟨by simp,cg⟩⟩
  have b := ncomp_insert_of_meets (f := ({x,c,u} : Finset α)) a
    ⟨c,mem_inter.mpr ⟨by simp,verts_mono (subset_insert _ _) cg⟩⟩
  apply connected_of_ncomp d.closed.1
  apply ncomp_insert_of_meets b
  exact ⟨x,mem_inter.mpr ⟨by simp,mem_verts_of_mem (mem_insert_self _ _) (by simp)⟩⟩

theorem same :
    size (expansion G x y t c u v) = size H ∧ value unitCost (expansion G x y t c u v) = 2 := by
  let M := expansion G x y t c u v
  let N := insert ({c,u,v} : Finset α) G
  have tauM : tau M = tau G + 2 := d.data.tau_swap d.base.old.1.edges_nonempty
  have vm : verts M = {t,x,y} ∪ verts G := by
    unfold M expansion Leaf.swap
    rw [verts_insert,verts_insert,verts_insert]
    have mem := d.inside
    ext p
    simp only [mem_union,mem_insert,mem_singleton]
    have := mem (mem_insert_self _ _)
    have : u ∈ verts G := mem (by simp)
    have : v ∈ verts G := mem (by simp)
    grind
  have n := congrArg Finset.card vm
  rw [card_union_of_disjoint d.data.fresh.symm,card_insert_of_notMem
    (by simp [d.data.tx,d.data.ty]),card_pair d.data.xy] at n
  have nx : x ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have ny : y ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have xl : x ∉ ({y,c,v} : Finset α) := by
    intro h
    have a := mem_inter.mpr ⟨h,show x ∈ ({t,x,y} : Finset α) by simp⟩
    rw [d.data.second,mem_singleton] at a
    exact d.data.xy a
  have m : M.card = G.card + 3 := by
    have fresh := d.data.fresh_leaf
    unfold M expansion Leaf.swap
    rw [card_insert_of_notMem (fun h => fresh (mem_verts_of_mem h (by simp))),
      card_insert_of_notMem (fun h =>
        (show x ∉ verts (insert ({y,c,v} : Finset α) G) by rw [verts_insert,mem_union]; exact not_or.mpr ⟨xl,nx⟩)
          (mem_verts_of_mem h (by simp))),
      card_insert_of_notMem (fun h => ny (mem_verts_of_mem h (by simp)))]
  have q := d.base
  have s := q.small
  have val := q.val
  change size M = _ ∧ value unitCost M = _
  unfold size at s ⊢
  rw [ordinary_value,q.tau_eq,q.support,card_insert_of_notMem q.new] at val
  rw [q.support,card_insert_of_notMem q.new] at s
  rw [ordinary_value]
  constructor <;> omega

theorem critical : Critical (expansion G x y t c u v) := by
  let M := expansion G x y t c u v
  let T : Finset α := {c,u,v}
  have hn := d.base.old.1.edges_nonempty
  have tm : tau M = tau G + 2 := d.data.tau_swap hn
  intro e he
  change tau (M.erase e) < tau M
  have arm : e = {x,c,u} ∨ e = {y,c,v} → tau (M.erase e) < tau M := by
    intro ha
    apply lt_of_le_of_ne (tau_mono d.closed.1.edges_nonempty (erase_subset _ _))
    intro eq
    have ar := d.data.arms_essential hn (erase_subset e M) eq
    rcases ha with rfl|rfl
    · exact notMem_erase _ _ ar.1
    · exact notMem_erase _ _ ar.2
  simp only [expansion, Leaf.swap, mem_insert] at he
  rcases he with rfl|h|h|he
  · obtain ⟨R,hr,_⟩ := exists_tauSet hn
    have hit : IsTransversal (M.erase {t,x,y}) (insert c R) := by
      intro r h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      simp only [M,expansion,Leaf.swap,mem_insert] at h
      rcases h with h|rfl|rfl|h
      · contradiction
      · exact ⟨c,by simp⟩
      · exact ⟨c,by simp⟩
      exact isTransversal_mono (subset_insert _ _) hr.1 _ h
    exact lt_of_le_of_lt ((tau_le_card hit).trans (card_insert_le _ _)) (by rw [tm,hr.2];omega)
  · exact arm (.inl h)
  · exact arm (.inr h)
  obtain ⟨R,hr,_⟩ := exists_tauSet (E := (insert T G).erase e)
    (fun _ h => card_pos.mp (by rw [d.base.linear.card3 _ (mem_of_mem_erase h)];decide))
  have ht : T ≠ e := fun eq => d.base.new (show T ∈ G from eq.symm ▸ he)
  obtain ⟨p,hp⟩ := hr.1 T (mem_erase.mpr ⟨ht,mem_insert_self _ _⟩)
  obtain ⟨pt,pr⟩ := mem_inter.mp hp
  have low : R.card < tau G + 1 := by
    rw [hr.2,← d.base.tau_eq]
    exact d.base.crit _ (mem_insert_of_mem he)
  have step : ∀ w, (w = x ∨ w = y) → (w = x ∨ p = c ∨ p = u) →
      (w = y ∨ p = c ∨ p = v) → tau (M.erase e) < tau M := by
    intro w tab fst snd
    have hit : IsTransversal (M.erase e) (insert w R) := by
      intro r h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      simp only [M,expansion,Leaf.swap,mem_insert] at h
      rcases h with rfl|rfl|rfl|h
      · exact ⟨w,by simp;tauto⟩
      · rcases fst with h|h
        · exact ⟨w,by simp [h]⟩
        exact ⟨p,mem_inter.mpr ⟨by simp;tauto,mem_insert_of_mem pr⟩⟩
      · rcases snd with h|h
        · exact ⟨w,by simp [h]⟩
        exact ⟨p,mem_inter.mpr ⟨by simp;tauto,mem_insert_of_mem pr⟩⟩
      exact isTransversal_mono (subset_insert _ _) hr.1 _ (mem_erase.mpr ⟨ne,mem_insert_of_mem h⟩)
    exact lt_of_le_of_lt ((tau_le_card hit).trans (card_insert_le _ _)) (by omega)
  simp only [T,mem_insert,mem_singleton] at pt
  by_cases pv : p = v
  · exact step x (by tauto) (by tauto) (by tauto)
  exact step y (by tauto) (by tauto) (by tauto)
end Centered

theorem Terminal.centered (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : ({c,u,v} : Finset α) ⊆ terminals f l x y)
    (cu : c ≠ u) (cv : c ≠ v) (uv : u ≠ v) : Centered H G x y t c u v := by
  have ext := a.exterior h.cl.1 eq
  have data := a.data
  have sub := ts.trans ext.2.2.2.1
  have q := (a.insertion h z eq ts (by simp [cu,cv,uv])).1
  have dis := disjoint_left.mp (data.fresh.mono_left sub)
  have nc := dis (show c ∈ ({c,u,v} : Finset α) by simp)
  have nu := dis (show u ∈ ({c,u,v} : Finset α) by simp)
  have nv := dis (show v ∈ ({c,u,v} : Finset α) by simp)
  refine ⟨cu,cv,uv,⟨data.xy,data.tx,data.ty,data.fresh,?_,?_,?_⟩,q,ext.1⟩
  · ext p
    simp only [mem_inter,mem_insert,mem_singleton] at *
    grind
  · ext p
    simp only [mem_inter,mem_insert,mem_singleton] at *
    grind
  intro p hp av
  have np := disjoint_left.mp data.fresh (available_mem av)
  apply q.unavailable p _ av
  simp only [mem_insert,mem_union,mem_singleton] at hp np ⊢
  grind

end JSP621.Score
