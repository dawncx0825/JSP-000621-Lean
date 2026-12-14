module
public import JSP621.FiveRealize
public import JSP621.FiveDoubleRank

/-! Before adding the top row, the only extra identifications involve
the two pairs at ports 0 and 3. Low rank and the two labeled witnesses
are the only possible obstructions at the identified point. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Merge Five Exterior
variable {α : Type*} [DecidableEq α] {N A D B : System α} {g : ℕ → α}
  {e f X Y : Finset α} {z : α}

theorem pair_fresh_rank (cl : ClassQ B) (fresh : z ∉ verts B) (nx : z ∉ X)
    (size : X.card = 2) : 3 ≤ rank B (insert z X) := by
  obtain ⟨J,hj,eq⟩ := rank_attained B (insert z X)
  have nz : z ∉ Exterior.support J ∪ X := fun h =>
    (mem_union.mp h).elim (fun hz => fresh (verts_mono hj hz)) nx
  have low := rank_le hj X
  rw [rank_pair cl.1 cl.2.1 size] at low
  rw [Exterior.weight,union_insert,card_insert_of_notMem nz] at eq
  unfold Exterior.weight at low
  omega

theorem two_pairs_sparse (cl : ClassQ B) (fresh : z ∉ verts B) (nx : z ∉ X) (ny : z ∉ Y)
    (sx : X.card = 2) (sy : Y.card = 2) (hi : 3 ≤ rank B (X ∪ Y)) :
    Sparse (insert (insert z X) (insert (insert z Y) B)) := by
  apply sparse_insert (sparse_insert cl.2.1 (pair_fresh_rank cl fresh ny sy))
  obtain ⟨J,hj,eq⟩ := rank_attained (insert (insert z Y) B) (insert z X)
  by_cases hit : insert z Y ∈ J
  · let K := J.erase (insert z Y)
    have sub : K ⊆ B := fun _ h => (mem_insert.mp (hj (mem_erase.mp h).2)).resolve_left
      (mem_erase.mp h).1
    have nz : z ∉ Exterior.support K ∪ (X ∪ Y) := fun h =>
      (mem_union.mp h).elim (fun hz => fresh (verts_mono sub hz))
        (fun hz => (mem_union.mp hz).elim nx ny)
    have hv : insert z (Exterior.support K ∪ (X ∪ Y)) ⊆ Exterior.support J ∪ insert z X := by
      refine insert_subset (mem_union_right _ (mem_insert_self _ _)) (union_subset ?_
        (union_subset ?_ ?_))
      · exact (support_mono (erase_subset _ _)).trans subset_union_left
      · exact (subset_insert _ _).trans subset_union_right
      exact fun _ h => mem_union_left _ (mem_verts_of_mem hit (mem_insert_of_mem h))
    have le := card_le_card hv
    rw [card_insert_of_notMem nz] at le
    have lo := hi.trans (rank_le sub _)
    have sz : K.card = J.card - 1 := card_erase_of_mem hit
    unfold Exterior.weight at lo eq
    omega
  have sub : J ⊆ B := fun _ h => (mem_insert.mp (hj h)).resolve_left fun eq => hit (eq ▸ h)
  rw [eq]
  exact (pair_fresh_rank cl fresh nx sx).trans (rank_le sub _)

theorem two_pairs_failure (cl : ClassQ B) (fresh : z ∉ verts B) (nx : z ∉ X) (ny : z ∉ Y)
    (sx : X.card = 2) (sy : Y.card = 2) (lin : IsL3 D)
    (sub : D ⊆ insert (insert z X) (insert (insert z Y) B)) (bad : ¬ ClassQ D) :
    rank B (X ∪ Y) ≤ 2 ∨ ∃ W ⊆ B, Realized W X Y := by
  by_cases hi : 3 ≤ rank B (X ∪ Y)
  case neg => left; omega
  right
  have sp := sparse_subset (two_pairs_sparse cl fresh nx ny sx sy hi) sub
  obtain ⟨U,hu,c⟩ := copy_of_bad (N := D) (fun free => bad ⟨⟨lin,free.1⟩,sp,free.2⟩)
  exact realized_of_copy c cl fresh (hu.trans sub) nx ny

namespace Diagram
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "G" => trimmed N A g
local notation "L" => stem N A g
local notation "P" => offPair N A g
local notation "O" => del N (verts A)
variable (d : Diagram N A g)
include d

theorem z_pair (h3 : {3} ∈ groups N A g) (he : e ∈ G) (ze : g 0 ∈ e) :
    e = insert (g 0) (P 0) ∨ e = insert (g 0) (P 3) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  rcases model_original ze with zu|zu
  · exact Or.inl (d.single_z hu d.zero zu (Or.inl rfl))
  exact Or.inr (d.single_z hu h3 zu (Or.inr rfl))

theorem stem_failure (h3 : {3} ∈ groups N A g) (bad : ¬ ClassQ L) :
    rank O (P 0 ∪ P 3) ≤ 2 ∨ ∃ W ⊆ O, Realized W (P 0) (P 3) := by
  have sub : L ⊆ R := (del_subset _ _).trans (del_subset _ _)
  have lin := d.identified.linear (model_old_linear d.toFiveFrame)
  have li : IsL3 L := ⟨fun _ h => lin.card3 _ (sub h),
    fun _ h _ k => lin.linear _ (sub h) _ (sub k)⟩
  have za := (d.point (i := 0) (by decide)).1
  have fresh : g 0 ∉ verts O := fun h => disjoint_left.mp (disjoint_verts_del _ _) h za
  apply two_pairs_failure d.exterior_class fresh (fun h => (mem_sdiff.mp h).2 za)
    (fun h => (mem_sdiff.mp h).2 za) (d.single d.zero).1 (d.single h3).1 li _ bad
  intro e he
  by_cases ze : g 0 ∈ e
  · rw [mem_insert,mem_insert]
    exact (d.z_pair h3 (mem_filter.mp he).1 ze).imp_right Or.inl
  exact mem_insert_of_mem (mem_insert_of_mem (d.stem_sub he ze))

end Diagram
end JSP621.Score.FiveFrame
