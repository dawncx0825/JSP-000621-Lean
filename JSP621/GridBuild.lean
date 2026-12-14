module
public import JSP621.GridLetters

/-! Two ways to split the five letters between a pair and a triple.
The alternative assignments keep the high-incidence letters on
opposite sides. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {q : Fin 5 → α} {x : α} {u b c d e : α}
local notation "B" => del N (verts A)
local notation "V" => verts A
namespace Rectangle
local notation "E" => ((N \ B) \ A)
local notation "X" => (univ.image q)
variable (r : Rectangle N A g q)
include r

theorem bounds : B ⊂ N ∧ (B).card + 11 = N.card ∧ (links N B).card ≤ 6 := by
  have sub := del_subset N V
  have dc : (B).card + 11 = N.card := by
    have := card_sdiff_add_card_eq_card r.base_removed
    have := card_sdiff_add_card_eq_card sub
    have := r.card
    have := r.arm_size
    omega
  refine ⟨⟨sub,fun h => by have := card_le_card h;omega⟩,dc,?_⟩
  refine le_trans (card_le_card ?_) r.arm_size.le
  intro e he
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨xe,xb⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨he,fun ha => disjoint_left.mp (disjoint_verts_del _ _) xb
    (mem_verts_of_mem ha xe)⟩

theorem independent {T : Finset α} (st : T ⊆ X) : T ∉ B := by
  intro ht
  have le := Exterior.rank_le (singleton_subset_iff.mpr ht) X
  have eq : Exterior.support {T} = T := by simp [Exterior.support]
  rw [r.full,Exterior.weight,eq,union_eq_right.mpr st,r.sizeX,card_singleton] at le
  omega

theorem basic (h : FiveHost H N A) (deg4 : ∀ x ∈ verts N, x ∉ V → deg N x ≤ 4)
    {P T : Finset α} (sz : P.card = 2) (nt : T.card = 3) (dis : Disjoint P T)
    (all : P ∪ T = X) (left : (P \ heavy.image q).card = 1)
    (right : (T \ heavy.image q).card = 2) :
    GridData H N B (heavy.image q) P T V := by
  let K := insert P (insert T B)
  have sp : P ⊆ X := all ▸ subset_union_left
  have st : T ⊆ X := all ▸ subset_union_right
  have vs : verts K ⊆ verts N \ V := by
    unfold K
    rw [verts_insert,verts_insert,←union_assoc,all]
    refine union_subset r.exterior fun _ hv => mem_sdiff.mpr ⟨verts_mono (del_subset _ _) hv,?_⟩
    exact disjoint_left.mp (disjoint_verts_del _ _) hv
  have fresh : Disjoint V (verts K) := disjoint_right.mpr fun _ hv => (mem_sdiff.mp (vs hv)).2
  have vb : (verts K).card + 7 ≤ (verts N).card := by
    have := card_le_card vs
    have := card_sdiff_add_card_eq_card (verts_mono r.sub)
    have := r.points
    omega
  have kb : K.card + 9 ≤ N.card := by
    have := r.bounds.2.1
    have := card_insert_le T (B)
    have le := card_insert_le P (insert T B)
    change K.card ≤ _ at le
    omega
  have small : size K + 7 < size H := by
    have := h.sz
    unfold size at *
    omega
  have kn : ∀ e ∈ K, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact card_pos.mp (by omega)
    rcases mem_insert.mp he with rfl|he
    · exact card_pos.mp (by omega)
    exact r.nonempty _ (mem_filter.mp he).1
  obtain ⟨Z,hz,_⟩ := exists_tauSet kn
  have low : 6 ≤ value unitCost K := by
    have cost := r.covered sp st dis hz.1
    rw [hz.2] at cost
    have val := h.val
    rw [ordinary_value] at val ⊢
    omega
  refine ⟨h.first,h.sz,r.lin,r.crit,r.co,h.rob,r.exterior_class,r.bounds.1,sz,nt,dis,
    by rw [all];exact image_mono q (subset_univ _),left,right,fun _ hx => r.few deg4 hx,
    r.points.ge,fresh,small,low,?_,r.bounds.2.2,r.independent st⟩
  intro x hx no
  rw [all]
  exact r.restore (mem_sdiff.mp (vs hx)).2 no

theorem split (h : FiveHost H N A) (deg4 : ∀ x ∈ verts N, x ∉ V → deg N x ≤ 4)
    (P T : Finset (Fin 5)) (shape : P.card = 2 ∧ T.card = 3 ∧ Disjoint P T ∧ P ∪ T = univ ∧
      (P \ heavy).card = 1 ∧ (T \ heavy).card = 2) :
    GridData H N B (heavy.image q) (P.image q) (T.image q) V := by
  obtain ⟨p,t,d,s,l,k⟩ := shape
  have sz : ∀ U : Finset (Fin 5), (U.image q \ heavy.image q).card = (U \ heavy).card := by
    intro U
    have a := card_sdiff_add_card_inter (U.image q) (heavy.image q)
    rw [← image_inter _ _ r.inject,card_image_of_injective _ r.inject,
      card_image_of_injective _ r.inject] at a
    have := card_sdiff_add_card_inter U heavy
    omega
  apply r.basic h deg4
  · rw [card_image_of_injective _ r.inject,p]
  · rw [card_image_of_injective _ r.inject,t]
  · rw [disjoint_iff_inter_eq_empty,←image_inter _ _ r.inject,
      disjoint_iff_inter_eq_empty.mp d,image_empty]
  · rw [← image_union,s]
  · rw [sz,l]
  rw [sz,k]
end Rectangle

local notation "P" => offPair N A g

theorem grid_build (a : FiveFrame N A g) (h : FiveHost H N A) (single : doubles N A g = ∅)
    (deg4 : ∀ x ∈ verts N, x ∉ V → deg N x ≤ 4) {u b c d e : α}
    (rank5 : Exterior.rank B {u,b,c,d,e} = 5)
    (p0 : P 0 = {u,b}) (p1 : P 1 = {u,c}) (p2 : P 2 = {b,d})
    (p3 : P 3 = {c,d}) (p4 : P 4 = {b,e}) (p5 : P 5 = {c,e}) :
    GridData H N B {b,c} {b,u} {c,d,e} V ∧ GridData H N B {b,c} {b,d} {c,u,e} V := by
  let q : Fin 5 → α := ![u,b,c,d,e]
  have r : Rectangle N A g q := by
    refine ⟨a,single,?_,?_⟩
    · intro i hi
      have li : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        rw [rim,mem_range] at hi
        omega
      rcases li with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [letters,image_insert,image_singleton]
      · exact p0
      · exact p1
      · exact p2
      · exact p3
      · exact p4
      exact p5
    rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
    simp only [image_insert,image_singleton]
    exact rank5
  constructor
  · simpa only [heavy,image_insert,image_singleton] using!
      r.split h deg4 {1,0} {2,3,4} (by decide)
  simpa only [heavy,image_insert,image_singleton] using!
    r.split h deg4 {1,3} {2,0,4} (by decide)

end JSP621.Score.FiveFrame
