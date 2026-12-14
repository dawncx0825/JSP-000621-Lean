module
public import JSP621.CopyCubic
public import JSP621.CircuitFinish

/-! The fully essential seven-point copy. Each rim vertex has a
unique exterior arm. The hub has none. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N A D : System α} {f l T e : Finset α}
  {x y t : α} {g : ℕ → α} {i : ℕ}

theorem two_links_of_cut (cf : CutFree N) (co : Connected N) (lin : IsL3 N)
    (n : D.Nonempty) (sub : D ⊂ N) (large : 2 ≤ (N \ D).card) :
    2 ≤ (links N D).card := by
  by_contra! low
  obtain ⟨e,he⟩ := link_exists co n sub
  have en := (mem_filter.mp he).1
  let Z := (N \ D).erase e
  have zn : Z.Nonempty := card_pos.mp (by unfold Z;rw [card_erase_of_mem en];omega)
  have away : Disjoint (verts D) (verts Z) := by
    apply disjoint_left.mpr
    intro p pd pz
    obtain ⟨a,ha,pa⟩ := in_verts_iff.mp pz
    obtain ⟨ne,hm⟩ := mem_erase.mp ha
    exact ne (card_le_one.mp (show (links N D).card ≤ 1 by omega) _
      (mem_filter.mpr ⟨hm,p,mem_inter.mpr ⟨pa,pd⟩⟩) _ he)
  have ds : Disjoint D Z := disjoint_sdiff_self_right.mono_right (erase_subset _ _)
  have eq : insert e Z = N \ D := insert_erase en
  have a := cf.2 D (insert e Z) n (insert_nonempty _ _) (by rw [eq];exact disjoint_sdiff_self_right)
    (by rw [eq,union_sdiff_of_subset sub.1])
  have b := cf.2 Z (insert e D) zn (insert_nonempty _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,ds.symm⟩)
    (by rw [union_comm,insert_union,union_comm,←insert_union,eq,union_comm,union_sdiff_of_subset sub.1])
  rw [verts_insert,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp away,union_empty] at a
  rw [verts_insert,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp away.symm,union_empty] at b
  have bound := card_le_card (show (verts D ∩ e) ∪ (verts Z ∩ e) ⊆ e from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (away.mono inter_subset_left inter_subset_left),
    lin.card3 _ (mem_sdiff.mp en).1] at bound
  omega

structure FiveFrame (N A : System α) (g : ℕ → α) : Prop where
  label : Label five A g
  sub : A ⊆ N
  lin : IsL3 N
  co : Connected N
  crit : Critical N
  cub : ∀ x ∈ verts A, deg N x = 3
  high : ∀ i ∈ rim, ¬ NearLow N (g i)
  del_ok : ∀ i ∈ rim, ClassQ (del N {g i}) ∧ Critical (del N {g i}) ∧ Connected (del N {g i})

theorem Label.frame {G : System α} (la : Label five A g) (a : Terminal H G f l x y t)
    (first : FirstQ H) (j : Joint H) (eq : value unitCost H = 2)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (sa : A ⊆ insert T G)
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x})) :
    FiveFrame (insert T G) A g := by
  have z := j.blank first
  have d := (a.insertion first z eq ts n).1
  have rob := a.robust_triple first z eq ts n
  have cp : Copy A := ⟨five,by simp,g,la⟩
  have cub := cp.cubic d first rob (la.F_proper a first z eq ts n sa) ok
  refine ⟨la,sa,d.linear,d.co,d.crit,cub,?_,?_⟩
  · intro i hi
    obtain ⟨v,two⟩ := la.rim_two (by simp) hi
    exact cp.no_near_low d first rob sa ok v two (cub _ v)
  intro i hi
  obtain ⟨v,two⟩ := la.rim_two (by simp) hi
  obtain ⟨_,_,cr,co,_⟩ := cp.rim_compatible d first j rob sa ok v two (cub _ v)
  exact ⟨ok _ v,cr,co⟩

namespace FiveFrame
variable (a : FiveFrame N A g)
include a

theorem inj : Set.InjOn g ↑seven := by rw [show seven = verts five by decide];exact a.label.inj
theorem card : A.card = 5 := a.label.card.symm.trans (by decide)
theorem points : (verts A).card = 7 := a.label.points.symm.trans (by decide)

theorem point (hi : i ∈ rim) : g i ∈ verts A ∧ deg A (g i) = 2 :=
  a.label.rim_two (by simp) hi

theorem arm_deg (hi : i ∈ rim) : deg (N \ A) (g i) = 1 := by
  have := split_degree a.sub (g i)
  obtain ⟨v,d⟩ := a.point hi
  have := a.cub _ v
  omega

theorem arm (hi : i ∈ rim) : ∃! e, e ∈ N \ A ∧ g i ∈ e := by
  have h := a.arm_deg hi
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < deg (N \ A) (g i) by omega)
  exact ⟨e,mem_filter.mp he,fun r hr => card_le_one.mp h.le _ (mem_filter.mpr hr) _ he⟩

theorem rim_of_external (he : e ∈ N \ A) (xe : x ∈ e) (xa : x ∈ verts A) :
    ∃ i ∈ rim, g i = x := by
  obtain ⟨i,iv,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by rw [a.label.support];exact xa)
  have := a.cub _ xa
  have := split_degree a.sub (g i)
  have := one_le_deg (mem_verts_of_mem he xe)
  exact ⟨i,a.label.rim_of_two (by simp) iv (by omega),rfl⟩

theorem no_hub (he : e ∈ N \ A) : g 6 ∉ e := by
  intro hx
  obtain ⟨i,hi,eq⟩ := a.rim_of_external he hx (a.label.vertex (by decide))
  have sub : rim ⊆ seven := by decide
  have h : i = 6 := a.inj (sub hi) (by decide) eq
  rw [h] at hi
  exact absurd hi (by decide)

end FiveFrame
end JSP621.Score
