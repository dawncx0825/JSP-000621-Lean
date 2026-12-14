module
public import JSP621.RealizedUnique
public import JSP621.Columns

/-! A pair of equal rank-two flats or a realized witness gives
the local rank constraint on the opposition cycle. -/
@[expose] public section
namespace JSP621.Exterior
open Finset
variable {α : Type*} [DecidableEq α] {B : Family α} {X Y Z P Q : Finset α}

def Meet (B : Family α) (X Y : Finset α) : Prop :=
  rank B (X ∪ Y) ≤ 2 ∨ ∃ W ⊆ B, Realized W X Y

theorem Meet.symm (d : Meet B X Y) : Meet B Y X := by
  rcases d with le|⟨W,s,w⟩
  · exact Or.inl (by rwa [union_comm])
  exact Or.inr ⟨W,s,w.symm⟩

theorem Meet.le (d : Meet B X Y) : rank B (X ∪ Y) ≤ 3 := by
  rcases d with lo|⟨W,s,w⟩
  · omega
  exact w.upper s

theorem absorb (d : rank B (X ∪ P) ≤ 2) (rx : rank B X = 2) (x : X ⊆ Z) :
    rank B (Z ∪ P) = rank B Z := by
  have sub := rank_submod B Z (X ∪ P)
  have lo := rank_mono B (show X ⊆ Z ∩ (X ∪ P) from subset_inter x subset_union_left)
  rw [←union_assoc,union_eq_left.mpr x] at sub
  have := rank_mono B (show Z ⊆ Z ∪ P from subset_union_left)
  omega

theorem Meet.generate (d : Meet B X P) (d' : Meet B Y P) (ne : X ≠ Y)
    (rx : rank B X = 2) (ry : rank B Y = 2) (x : X ⊆ Z) (y : Y ⊆ Z) :
    rank B (Z ∪ P) = rank B Z := by
  rcases d with lo | ⟨W,s,w⟩
  · exact absorb lo rx x
  rcases d' with lo | ⟨V,t,v⟩
  · exact absorb lo ry y
  exact w.generate v ne s t x y

def gridPairs (X Y Z P : Finset α) : Prop :=
  ∃ a b c d : α, X = {a,b} ∧ Y = {a,c} ∧ Z = {b,d} ∧ P = {c,d}

theorem gridPairs.swap (h : gridPairs X Y Z P) : gridPairs Y X P Z := by
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨a,c,b,d,rfl,rfl,rfl,rfl⟩

theorem add_point_le (B : Family α) (X : Finset α) (x : α) :
    rank B (insert x X) ≤ rank B X + 1 := by
  obtain ⟨J,s,r⟩ := rank_attained B X
  have le := rank_le s (insert x X)
  unfold weight at le r
  rw [union_insert] at le
  have := card_insert_le x (support J ∪ X)
  omega

theorem gridPairs.bound (h : gridPairs X Y Z P) (B : Family α) :
    rank B (X ∪ Y ∪ (Z ∪ P)) ≤ 4 ∧
    rank B (X ∪ Y ∪ (Z ∪ P)) ≤ rank B (X ∪ Y) + 1 ∧
    rank B (X ∪ Y ∪ (Z ∪ P)) ≤ rank B (Z ∪ P) + 1 := by
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := h
  have eq : ({a,b} ∪ {a,c} ∪ ({b,d} ∪ {c,d}) : Finset α) = {a,b,c,d} := by
    ext
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have u : ({a,b,c,d} : Finset α) = insert d ({a,b} ∪ {a,c}) := by
    ext
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have v : ({a,b,c,d} : Finset α) = insert a ({b,d} ∪ {c,d}) := by
    ext
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  rw [eq]
  refine ⟨(rank_card B _).trans ?_,by rw [u];apply add_point_le,by rw [v];apply add_point_le⟩
  have := card_insert_le a {b,c,d}
  have := card_insert_le b {c,d}
  have := card_le_two (a:=c) (b:=d)
  omega

end JSP621.Exterior
