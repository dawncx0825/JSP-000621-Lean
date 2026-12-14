module
public import JSP621.FiveStem

/-! Section 13.1. For six separate arms an inadmissible merger yields
one of the four rank drops, a transversal partition, or a labeled
exterior witness on the opposite pair. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Merge Five Exterior
variable {α : Type*} [DecidableEq α] {N A J : System α} {g : ℕ → α}
  {e f X Y U W : Finset α} {z : α}

def Cross (X Y U W : Finset α) : Prop :=
  ∃ a b c d, X = {a,b} ∧ Y = {c,d} ∧ U = {a,c} ∧ W = {b,d}

theorem cross_of_intersections (xy : Disjoint X Y) (uw : Disjoint U W)
    (sx : X.card = 2) (sy : Y.card = 2) (su : U.card = 2) (sw : W.card = 2)
    (xu : ¬ Disjoint X U) (xw : ¬ Disjoint X W)
    (yu : ¬ Disjoint Y U) (yw : ¬ Disjoint Y W) : Cross X Y U W := by
  obtain ⟨a,ax,au⟩ := not_disjoint_iff.mp xu
  obtain ⟨b,bx,bw⟩ := not_disjoint_iff.mp xw
  obtain ⟨c,cy,cu⟩ := not_disjoint_iff.mp yu
  obtain ⟨d,dy,dw⟩ := not_disjoint_iff.mp yw
  have pair : ∀ {x y : α} {P : Finset α}, x ∈ P → y ∈ P → P.card = 2 → x ≠ y →
      P = {x,y} := fun hx hy n ne =>
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [n,card_pair ne])).symm
  exact ⟨a,b,c,d,pair ax bx sx (fun eq => disjoint_left.mp uw au (eq.symm ▸ bw)),
    pair cy dy sy (fun eq => disjoint_left.mp uw cu (eq.symm ▸ dw)),
    pair au cu su (fun eq => disjoint_left.mp xy ax (eq.symm ▸ cy)),
    pair bw dw sw (fun eq => disjoint_left.mp xy bx (eq.symm ▸ dy))⟩

local notation "G" => trimmed N A g
local notation "P" => offPair N A g
local notation "V" => top g
local notation "B" => del N (verts A)
namespace Diagram
variable (d : Diagram N A g) (h3 : {3} ∈ groups N A g)
include d h3

theorem partition (he : Bridge N A g e) (hf : Bridge N A g f) (ne : e ≠ f) :
    Cross (P 0) (P 3) (P 1) (P 2) := by
  have hit : ∀ i, Bridge N A g (insert (g 0) (P i)) →
      ¬ Disjoint (P i) (P 1) ∧ ¬ Disjoint (P i) (P 2) := by
    intro i h
    have za := (d.point (i := 0) (by decide)).1
    exact ⟨fun p => h.2.2.1 (disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 za,p⟩),
      fun p => h.2.2.2 (disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 za,p⟩)⟩
  have both : Bridge N A g (insert (g 0) (P 0)) ∧ Bridge N A g (insert (g 0) (P 3)) := by
    rcases d.z_pair h3 he.1 he.2.1 with rfl|rfl <;>
      rcases d.z_pair h3 hf.1 hf.2.1 with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨he,hf⟩
    · exact ⟨hf,he⟩
    exact (ne rfl).elim
  exact cross_of_intersections d.d03 d.d12 (d.single d.zero).1 (d.single h3).1
    (d.single d.one).1 (d.single d.two).1
    (hit 0 both.1).1 (hit 0 both.1).2 (hit 3 both.2).1 (hit 3 both.2).2

theorem row_failure (sub : J ⊆ G) (zj : g 0 ∈ verts J)
    (p1 : P 1 ⊆ verts J) (p2 : P 2 ⊆ verts J)
    (gap : ∀ X ⊆ verts J, Disjoint X V →
       rank B X ≤ ((J.filter (g 0 ∈ ·)).card : ℤ) + 1) :
    rank B (({0,1,2} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({1,2,3} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({0,1,2,3} : Finset ℕ).biUnion P) ≤ 3 := by
  let Z := J.filter (g 0 ∈ ·)
  let E := insert (g 0) (P 0)
  let F := insert (g 0) (P 3)
  have sz : Z ⊆ {E,F} := by
    intro e he
    rw [mem_insert,mem_singleton]
    exact d.z_pair h3 (sub (mem_filter.mp he).1) (mem_filter.mp he).2
  have er : E ∈ Z → P 0 ⊆ verts J := fun h _ hx =>
    mem_verts_of_mem (mem_filter.mp h).1 (mem_insert_of_mem hx)
  have fr : F ∈ Z → P 3 ⊆ verts J := fun h _ hx =>
    mem_verts_of_mem (mem_filter.mp h).1 (mem_insert_of_mem hx)
  have low : ∀ I : Finset ℕ, (∀ i ∈ I, P i ⊆ verts J) →
      rank B (I.biUnion P) ≤ (Z.card : ℤ) + 1 := by
    intro I h
    exact gap _ (biUnion_subset_iff_forall_subset.mpr h) (d.pairs_out _)
  by_cases both : E ∈ Z ∧ F ∈ Z
  · right;right
    have lim := (card_le_card sz).trans card_le_two
    refine (low _ ?_).trans (by omega)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact er both.1
    · exact p1
    · exact p2
    exact fr both.2
  have one : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have u := sz he
    have v := sz hf
    simp only [mem_insert,mem_singleton] at u v
    grind only
  obtain ⟨e,he,ze⟩ := in_verts_iff.mp zj
  have ez : e ∈ Z := mem_filter.mpr ⟨he,ze⟩
  have u := sz ez
  rw [mem_insert,mem_singleton] at u
  rcases u with rfl|rfl
  · left
    refine (low _ ?_).trans (by omega)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact er ez
    · exact p1
    exact p2
  right;left
  refine (low _ ?_).trans (by omega)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact p1
  · exact p2
  exact fr ez
end Diagram

theorem failure (a : FiveFrame N A g) (eq : doubles N A g = ∅)
    (d03 : Disjoint (P 0) (P 3)) (d12 : Disjoint (P 1) (P 2))
    (bad : ¬ ClassQ (Five.model N A g)) :
    rank B (P 0 ∪ P 3) ≤ 2 ∨
    rank B (({0,1,2} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({1,2,3} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({0,1,2,3} : Finset ℕ).biUnion P) ≤ 3 ∨
    (∃ a b c d, P 0 = {a,b} ∧ P 3 = {c,d} ∧ P 1 = {a,c} ∧ P 2 = {b,d}) ∨
    ∃ W ⊆ B, Realized W (P 0) (P 3) := by
  have d : Diagram N A g := ⟨a,by rw [a.groups_eq,eq];decide,
    by rw [a.groups_eq,eq];decide,by rw [a.groups_eq,eq];decide,d03,d12⟩
  have h3 : {3} ∈ groups N A g := by rw [a.groups_eq,eq];decide
  rcases d.failure bad with low|⟨J,hj,zj,p1,p2,gap⟩|⟨e,f,he,hf,ne⟩
  · rcases d.stem_failure h3 low with l|w
    · exact Or.inl l
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr w))))
  · rcases d.row_failure h3 hj zj p1 p2 gap with l|l|l
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr (Or.inl l))
    exact Or.inr (Or.inr (Or.inr (Or.inl l)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d.partition h3 he hf ne)))))

end JSP621.Score.FiveFrame
