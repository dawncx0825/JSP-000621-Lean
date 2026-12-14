module
public import JSP621.LeafTransfer
public import JSP621.Splice

/-! Insertion of an ordinary leaf preserves Q-freeness and sparsity.
The two old neighbors in the substitution belong to separate arms. -/
@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {e : Finset α} {t : α}

private def ring : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

private theorem ring_min :
    ∀ i : Fin 8, ∃ a ∈ ring, ∃ b ∈ ring, a ≠ b ∧ i ∈ a ∧ i ∈ b := by
  decide +kernel

theorem QFree.fresh (hq : QFree H) (ht : t ∉ verts H) (he : t ∈ e) :
    QFree (insert e H) := by
  rintro g hg ⟨h0,h1,h2,h3,h4,h5⟩
  have all : ∀ a ∈ ring, a.image g ∈ insert e H := by
    intro a h
    simp only [ring,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  have avoid : ∀ i, g i ≠ t := by
    intro i hi
    obtain ⟨a,ha,b,hb,ne,ia,ib⟩ := ring_min i
    have exactE : ∀ c ∈ ring, i ∈ c → c.image g = e := by
      intro c hc ic
      exact (mem_insert.mp (all c hc)).resolve_right fun hm =>
        ht (mem_verts_of_mem hm (hi ▸ mem_image_of_mem g ic))
    exact ne (image_injective hg ((exactE a ha ia).trans (exactE b hb ib).symm))
  have old : ∀ a ∈ ring, a.image g ∈ H := by
    intro a ha
    apply (mem_insert.mp (all a ha)).resolve_left
    intro eq
    rw [← eq] at he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact avoid i hi
  apply hq g hg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {6,0,1} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,2,3} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,4,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,5,0} (by decide)

theorem ClassQ.add_leaf (h : ClassQ H) (ht : t ∉ verts H) (he : t ∈ e)
    (n : e.card = 3) (lin : ∀ f ∈ H, (f ∩ e).card ≤ 1) :
    ClassQ (insert e H) := by
  refine ⟨⟨IsL3_insert h.1.1 n lin,F7Free_insert_of_fresh h.1.2 he ht⟩,
    Exterior.sparse_insert h.2.1 ?_,h.2.2.fresh ht he⟩
  open Exterior in
    obtain ⟨J,hj,eq⟩ := rank_attained H e
    rcases J.eq_empty_or_nonempty with rfl|hn
    · simp [Exterior.weight,support,n] at eq
      omega
    have hv : t ∉ support J := fun hm => ht (verts_mono hj hm)
    have hs : support J ⊂ support J ∪ e :=
      ⟨subset_union_left,fun rev => hv (rev (mem_union_right _ he))⟩
    have hc := card_lt_card hs
    have hn' := sparse_count (h.1.mono hj) (sparse_subset h.2.1 hj) hn
    change J.card + 2 ≤ (support J).card at hn'
    unfold Exterior.weight at eq
    omega

namespace Leaf
open Block Score
variable {G : System α} {k : Fin 3} {g : ℕ → α} {f l : Finset α} {x y : α} {i j : ℕ}

theorem Data.fresh_leaf (d : Data G f l x y t) : t ∉ verts (insert f (insert l G)) := by
  intro hv
  obtain ⟨e,hm,ht⟩ := in_verts_iff.mp hv
  rw [mem_insert,mem_insert] at hm
  rcases hm with rfl|rfl|hm
  · exact d.tx (mem_singleton.mp (d.first ▸ mem_inter.mpr ⟨ht,by simp⟩))
  · exact d.ty (mem_singleton.mp (d.second ▸ mem_inter.mpr ⟨ht,by simp⟩))
  exact disjoint_left.mp d.fresh (mem_verts_of_mem hm ht) (by simp)

theorem Data.class_swap (d : Data G f l x y t) (h : ClassQ (insert f (insert l G))) :
    ClassQ (swap G f l x y t) := by
  refine h.add_leaf d.fresh_leaf (by simp) (by simp [d.tx,d.ty,d.xy]) ?_
  intro e he
  simp only [mem_insert] at he
  rcases he with rfl|rfl|he
  · rw [d.first,card_singleton]
  · rw [d.second,card_singleton]
  have hd : Disjoint e {t,x,y} :=
    d.fresh.mono_left (fun _ hx => mem_verts_of_mem he hx)
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
  decide

theorem swap_closed (a : TwoArms H k g f l i j) (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (h : ClassQ H)
    (d : Data (del H (inside g)) f l (g i) (g j) t) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ClassQ M ∧ size M + 9 ≤ size H := by
  have hs := comparison a hg hb t
  refine ⟨d.class_swap ?_,?_⟩
  · rw [delete_base a hb]
    exact h.sub sdiff_subset
  unfold size
  omega

end Leaf
end JSP621
