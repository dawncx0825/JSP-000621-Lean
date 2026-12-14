module
public import JSP621.FiveRowLoss

/-! With an arm on ports 3 and 4, peeling port 4 leaves only
one arm through the identified point. Thus a row obstruction
requires rank at most two on the three surviving pairs. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Merge Five
variable {α : Type*} [DecidableEq α] {N A J : System α} {g : ℕ → α}
  {e f : Finset α} {i : ℕ} {x : α} {I : Finset ℕ}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "G" => trimmed N A g
local notation "L" => stem N A g
local notation "P" => offPair N A g
local notation "V" => top g
local notation "B" => del N (verts A)

namespace Diagram
variable (d : Diagram N A g)
include d

theorem single_z {u : Finset α} (hu : u ∈ N \ A) (hi : {i} ∈ groups N A g)
    (iu : g i ∈ u) (iz : i = 0 ∨ i = 3) :
    u.image (send (g 0) (g 3)) = insert (g 0) (P i) := by
  obtain ⟨_,dis,arm⟩ := d.single hi
  have eq := (d.arm (group_sub hi (mem_singleton_self _))).unique
    ⟨hu,iu⟩ ⟨arm,mem_insert_self _ _⟩
  rw [eq,image_insert]
  have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
  rw [(image_congr fix).trans image_id]
  rcases iz with rfl|rfl
  · rw [show send _ _ (g 0) = g 0 from ite_eq_right d.identified.ne]
  rw [show send _ _ (g 3) = g 0 from ite_eq_left rfl]

theorem stem_sub (he : e ∈ L) (no : g 0 ∉ e) : e ∈ B := by
  obtain ⟨hg,dis⟩ := mem_filter.mp he
  apply d.off hg
  apply disjoint_left.mpr
  intro x xe xv
  exact (mem_insert.mp xv).elim (fun eq => no (eq ▸ xe)) (disjoint_left.mp dis xe)

theorem pairs_out (I : Finset ℕ) : Disjoint (I.biUnion P) V := by
  apply disjoint_left.mpr
  intro x hx xv
  obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
  exact (mem_sdiff.mp xi).2 (d.row_sub (mem_union_left _ xv))

theorem last_arm (eq : doubles N A g = {{3,4}}) (he : e ∈ G) (ze : g 0 ∈ e) :
    e = insert (g 0) (P 0) := by
  obtain ⟨he,dis⟩ := mem_filter.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  rcases model_original ze with zu|zu
  · exact d.single_z hu d.zero zu (Or.inl rfl)
  have dd : ({3,4} : Finset ℕ) ∈ doubles N A g := eq.symm ▸ mem_singleton_self _
  obtain ⟨w,_,hw,_⟩ := d.double_arm dd
  have uq := (d.arm (i:=3) (by decide)).unique ⟨hu,zu⟩ ⟨hw,by simp⟩
  have four : g 4 ∈ u := by rw [uq]; simp
  exact (disjoint_left.mp dis (mem_image.mpr ⟨_,four,ite_eq_right
    (pair_ne d.toFiveFrame (by decide) (by decide) (by decide))⟩) (show g 4 ∈ bot g by simp [bot])).elim

theorem last_class (eq : doubles N A g = {{3,4}}) : ClassQ L := by
  have sub : L ⊆ R := (del_subset _ _).trans (del_subset _ _)
  have lin := d.identified.linear (model_old_linear d.toFiveFrame)
  have li : IsL3 L := ⟨fun _ h => lin.card3 _ (sub h),
    fun _ h _ k => lin.linear _ (sub h) _ (sub k)⟩
  apply peel li (show L ∩ B ⊆ L from inter_subset_left) (d.exterior_class.sub inter_subset_right)
  intro e he ne
  have ze : g 0 ∈ e := by
    by_contra h
    exact ne (mem_inter.mpr ⟨he,d.stem_sub he h⟩)
  exact ⟨_,ze,fun f hf zf => (d.last_arm eq (mem_filter.mp hf).1 zf).trans
    (d.last_arm eq (mem_filter.mp he).1 ze).symm⟩

end Diagram

theorem double_rank (a : FiveFrame N A g) (eq : doubles N A g = {{3,4}})
    (d03 : Disjoint (P 0) (P 3)) (d12 : Disjoint (P 1) (P 2))
    (bad : ¬ ClassQ (Five.model N A g)) :
    Exterior.rank B (({0,1,2} : Finset ℕ).biUnion P) ≤ 2 := by
  have d : Diagram N A g := ⟨a,by rw [a.groups_eq,eq];decide,
    by rw [a.groups_eq,eq];decide,by rw [a.groups_eq,eq];decide,d03,d12⟩
  rcases d.failure bad with low|⟨J,hj,zj,p1,p2,gap⟩|⟨e,f,he,hf,ne⟩
  · exact (low (d.last_class eq)).elim
  · obtain ⟨e,he,ze⟩ := in_verts_iff.mp zj
    have low : (J.filter (g 0 ∈ ·)).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      exact (d.last_arm eq (hj (mem_filter.mp hu).1) (mem_filter.mp hu).2).trans
        (d.last_arm eq (hj (mem_filter.mp hv).1) (mem_filter.mp hv).2).symm
    have p0 : P 0 ⊆ verts J := by
      rw [d.last_arm eq (hj he) ze] at he
      exact fun _ h => mem_verts_of_mem he (mem_insert_of_mem h)
    refine (gap _ ?_ (d.pairs_out _)).trans (by omega)
    intro x hx
    obtain ⟨i,hi,xp⟩ := mem_biUnion.mp hx
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact p0 xp
    · exact p1 xp
    exact p2 xp
  exact (ne ((d.last_arm eq he.1 he.2.1).trans (d.last_arm eq hf.1 hf.2.1).symm)).elim

end JSP621.Score.FiveFrame
