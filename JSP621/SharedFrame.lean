module
public import JSP621.SharedRank

/-! A cubic five-edge frame with six separate arms. No deletion
hypothesis is imposed on the second row. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H N A D : System α} {f l T e : Finset α}
  {x y t : α} {g : ℕ → α} {i j : ℕ}

structure SharedFrame (N A : System α) (g : ℕ → α) : Prop where
  label : Label five A g
  sub : A ⊆ N
  lin : IsL3 N
  co : Connected N
  crit : Critical N
  cub : ∀ x ∈ verts A, deg N x = 3
  ordinary : ClassQ (N \ A)
  single : ∀ {i : ℕ}, i ∈ rim → (offPair N A g i).card = 2 ∧
    Disjoint (offPair N A g i) (verts A) ∧ insert (g i) (offPair N A g i) ∈ N \ A

namespace SharedFrame
variable (a : SharedFrame N A g)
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

theorem pair_ne (hi : i ∈ seven) (hj : j ∈ seven) (dif : i ≠ j) :
    g i ≠ g j := fun e => dif (a.inj hi hj e)

theorem low_at (hx : x ∈ verts A) : deg (N \ A) x ≤ 1 := by
  have := split_degree a.sub x
  have cp : Copy A := ⟨five,by simp,g,a.label⟩
  have := cp.low x hx
  have := a.cub x hx
  omega

theorem external (hi : i ∈ rim) (he : e ∈ N \ A) (ie : g i ∈ e) :
    e = insert (g i) (offPair N A g i) :=
  (a.arm hi).unique ⟨he,ie⟩ ⟨(a.single hi).2.2,mem_insert_self _ _⟩

theorem distinct (hi : i ∈ rim) (hj : j ∈ rim) (ne : i ≠ j) :
    offPair N A g i ≠ offPair N A g j := by
  obtain ⟨sz,_,h⟩ := a.single hi
  obtain ⟨_,dis,k⟩ := a.single hj
  intro eq
  have dif : insert (g i) (offPair N A g i) ≠ insert (g j) (offPair N A g j) := by
    intro q
    have mem : g i ∈ insert (g j) (offPair N A g j) := q ▸ mem_insert_self _ _
    have same := (mem_insert.mp mem).resolve_right
      (fun hx => disjoint_left.mp dis hx (a.point hi).1)
    have u : rim ⊆ seven := by decide
    exact ne (a.inj (u hi) (u hj) same)
  have lim := a.lin.linear _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1 dif
  have := (card_le_card (subset_inter (subset_insert (g i) (offPair N A g i))
    (by rw [eq];exact subset_insert _ _))).trans lim
  omega

theorem exterior_class : ClassQ (del N (verts A)) := by
  apply a.ordinary.sub
  intro e he
  obtain ⟨en,dis⟩ := mem_filter.mp he
  obtain ⟨x,xe⟩ := card_pos.mp (show 0 < e.card by rw [a.lin.card3 e en];decide)
  exact mem_sdiff.mpr ⟨en,fun ea => disjoint_left.mp dis xe (mem_verts_of_mem ea xe)⟩

theorem relabel {σ : ℕ → ℕ} (lab : Label five five σ) (perm : rim.image σ = rim) :
    SharedFrame N A (g ∘ σ) :=
  ⟨lab.comp a.label,a.sub,a.lin,a.co,a.crit,a.cub,a.ordinary,
    fun {_} hi => a.single (perm ▸ mem_image_of_mem σ hi)⟩

end SharedFrame
end JSP621.Score
