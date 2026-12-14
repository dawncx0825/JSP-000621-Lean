module
public import JSP621.CopyClass
public import JSP621.CopyFacts
public import JSP621.Splice

/-! An obstruction to inserting a row on three of four independent
points uses exactly one new point per old edge outside the four-set.
Distinct insertions force disjoint old edges and disjoint outside
points. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {B I J D : System α} {U X : Finset α}
  {x y t : α} {e : Finset α}

structure FourSet (B : System α) (U : Finset α) : Prop where
  cl : ClassQ B
  size : U.card = 4
  rank4 : rank B U = 4
  linear : ∀ e ∈ B, (e ∩ U).card ≤ 1
  low : ∀ x ∈ U, deg B x ≤ 3

structure OpenRow (B : System α) (U : Finset α) (x : α) (I : System α) : Prop where
  point : x ∈ U
  sub : I ⊆ B
  copy : Copy (insert (U.erase x) I)

namespace FourSet
variable (d : FourSet B U)
include d

theorem rank_lower (sub : I ⊆ B) : I.card ≤ (verts I \ U).card := by
  have le := rank_le sub U
  have := card_union_add_card_inter (verts I) U
  have := card_sdiff_add_card_inter (verts I) U
  have := d.size
  rw [Exterior.weight,d.rank4] at le
  change (4 : ℤ) ≤ ((verts I ∪ U).card : ℤ) - I.card at le
  omega

theorem open_row (hx : x ∈ U) (bad : ¬ ClassQ (insert (U.erase x) B)) :
    ∃ I, OpenRow B U x I := by
  have sz : (U.erase x).card = 3 := by rw [card_erase_of_mem hx,d.size]
  have lin : IsL3 (insert (U.erase x) B) := IsL3_insert d.cl.1.1 sz fun e he =>
    (card_le_card (inter_subset_inter (Subset.refl e) (erase_subset x U))).trans (d.linear e he)
  have high : 3 ≤ rank B (U.erase x) := by
    have h := rank_submod B (U.erase x) {x}
    have e : U.erase x ∪ {x} = U := by rw [union_comm,singleton_union,insert_erase hx]
    have nonneg : 0 ≤ rank B (U.erase x ∩ {x}) := by
      obtain ⟨K,ks,eq⟩ := rank_attained B (U.erase x ∩ {x})
      have := d.rank_lower ks
      have le := card_le_card (show verts K \ U ⊆ verts K ∪ (U.erase x ∩ {x}) from
        sdiff_subset.trans subset_union_left)
      rw [eq,Exterior.weight]
      change 0 ≤ ((verts K ∪ (U.erase x ∩ {x})).card : ℤ) - K.card
      omega
    rw [e,d.rank4] at h
    have he := rank_card B {x}
    rw [card_singleton] at he
    omega
  obtain ⟨A,sa,c⟩ := copy_of_bad (show ¬ (F7Free (insert (U.erase x) B) ∧
      QFree (insert (U.erase x) B)) from fun ok =>
    bad ⟨⟨lin,ok.1⟩,sparse_insert d.cl.2.1 high,ok.2⟩)
  have ua : U.erase x ∈ A := by
    by_contra no
    exact c.not_class (show A ⊆ B from fun _ h =>
      (mem_insert.mp (sa h)).resolve_left fun eq => no (eq ▸ h)) d.cl
  exact ⟨A.erase (U.erase x),hx,fun _ h =>
    (mem_insert.mp (sa (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1,
    by rw [insert_erase ua];exact c⟩
end FourSet

namespace OpenRow
local notation "T" => (U.erase x)
variable (p : OpenRow B U x I)
include p

theorem fresh (d : FourSet B U) : T ∉ I := by
  intro h
  have le := d.linear _ (p.sub h)
  rw [inter_eq_left.mpr (erase_subset _ _),card_erase_of_mem p.point,d.size] at le
  omega

theorem meets (d : FourSet B U) : T ⊆ verts I := by
  intro t ht
  have low := p.copy.low _ (mem_verts_of_mem (mem_insert_self _ _) ht)
  have eq := E757.deg_erase_add_one (show T ∈ insert T I from mem_insert_self _ _) ht
  rw [erase_insert (p.fresh d)] at eq
  exact mem_verts_of_deg_pos (by omega)

theorem counts (d : FourSet B U) : (verts I \ U).card = I.card ∧ verts I ∩ U = T := by
  have gap := p.copy.gap
  rw [verts_insert,union_eq_right.mpr (p.meets d),card_insert_of_notMem (p.fresh d)] at gap
  have sub := subset_inter (p.meets d) (erase_subset _ _)
  have := card_le_card sub
  have := card_sdiff_add_card_inter (verts I) U
  have := d.rank_lower p.sub
  have n := card_erase_add_one p.point
  have := d.size
  exact ⟨by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem proper (d : FourSet B U) (sub : D ⊂ I) (ne : D.Nonempty) :
    D.card < (verts D \ U).card := by
  have n : T ∉ D := fun h => p.fresh d (sub.1 h)
  have hi : insert T D ⊂ insert T I := by
    refine ⟨insert_subset_insert _ sub.1,fun h => sub.2 fun _ he => ?_⟩
    exact (mem_insert.mp (h (mem_insert_of_mem he))).resolve_left fun eq => p.fresh d (eq ▸ he)
  have low := p.copy.strict_gap hi (by rw [card_insert_of_notMem n];have := ne.card_pos;omega)
  have sub' : T ∪ verts D ⊆ T ∪ (verts D \ U) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_union_left _ h
    by_cases tu : t ∈ U
    · exact mem_union_left _ ((p.counts d).2 ▸ mem_inter.mpr ⟨verts_mono sub.1 h,tu⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,tu⟩)
  have := (card_le_card sub').trans (card_union_le _ _)
  rw [verts_insert,card_insert_of_notMem n] at low
  have := card_erase_add_one p.point
  have := d.size
  omega

theorem apart (d : FourSet B U) (q : OpenRow B U y J) (ne : x ≠ y) :
    Disjoint I J ∧ Disjoint (verts I \ U) (verts J \ U) := by
  have le := d.rank_lower (union_subset p.sub q.sub)
  rw [verts_union,union_sdiff_distrib] at le
  have a := card_union_add_card_inter (verts I \ U) (verts J \ U)
  have b := card_union_add_card_inter I J
  rw [(p.counts d).1,(q.counts d).1] at a
  have cap : ((verts I \ U) ∩ (verts J \ U)).card ≤ (I ∩ J).card := by omega
  have low := (card_le_card (show verts (I ∩ J) \ U ⊆ (verts I \ U) ∩ (verts J \ U) from
    subset_inter (sdiff_subset_sdiff (verts_mono inter_subset_left) (Subset.refl _))
      (sdiff_subset_sdiff (verts_mono inter_subset_right) (Subset.refl _)))).trans cap
  have diff : I ≠ J := by
    rintro rfl
    have z := ((p.counts d).2.symm.trans (q.counts d).2)
    exact notMem_erase _ _ (z.symm ▸ mem_erase.mpr ⟨ne,p.point⟩)
  have zero : I ∩ J = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    by_cases rev : I ⊆ I ∩ J
    · exact low.not_gt (q.proper d ⟨inter_subset_right,fun r =>
        diff (Subset.antisymm (rev.trans inter_subset_right) (r.trans inter_subset_left))⟩ hn)
    exact low.not_gt (p.proper d ⟨inter_subset_left,rev⟩ hn)
  rw [zero,card_empty] at cap
  exact ⟨disjoint_iff_inter_eq_empty.mpr zero,disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero cap))⟩
end OpenRow
end JSP621.Score
