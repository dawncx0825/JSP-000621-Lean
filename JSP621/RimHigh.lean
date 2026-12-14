module
public import JSP621.RimLow

/-! Four-arm spans and reduction to the two overlapping grids. -/
@[expose] public section
namespace JSP621.Score.Board
open E757 PA757 Finset Block Obstruction Exterior FiveFrame
variable {α : Type*} [DecidableEq α] {B : System α} {p : ℕ → Finset α}
local notation "R" => (lines B p)

variable (q : Board B p)
include q

theorem triples : 3 ≤ R {0,1,2} ∧ 3 ≤ R {1,2,3} ∧
    3 ≤ R {0,1,3} ∧ 3 ≤ R {0,2,3} := by
  refine ⟨q.triple,?_,?_,?_⟩
  · have := ((q.perm sym_ab).perm sym_flip).triple
    rwa [image,image,show (({0,1,2} : Finset ℕ).image flip).image ab = {1,2,3} by decide] at this
  · have := (q.perm sym_flip).triple
    rwa [image,show ({0,1,2} : Finset ℕ).image flip = {0,1,3} by decide] at this
  have := (q.perm sym_ab).triple
  rwa [image,show ({0,1,2} : Finset ℕ).image ab = {0,2,3} by decide] at this

theorem alternatives (l : 4 ≤ R {0,1,2,3}) :
    Meet B (p 0) (p 3) ∧ Meet B (p 1) (p 2) ∨ gridPairs (p 0) (p 1) (p 2) (p 3) :=
  q.choice l q.triples.1 q.triples.2.1 q.triples.2.2.1 q.triples.2.2.2

theorem span : 4 ≤ R {0,1,2,3} := by
  by_contra! small
  have t := q.total
  have a := submod B p {0,1,2,3} {0,1,4,5} rim {0,1} (by decide) (by decide)
  have b := submod B p {0,1,2,3} {2,3,4,5} rim {2,3} (by decide) (by decide)
  have ra := (q.one (i:=0) (by decide)).ge.trans
    (mono B p (show ({0} : Finset ℕ) ⊆ {0,1} by decide))
  have rb := (q.one (i:=2) (by decide)).ge.trans
    (mono B p (show ({2} : Finset ℕ) ⊆ {2,3} by decide))
  have ac4 : 4 ≤ lines B (p ∘ ac) {0,1,2,3} := by
    rw [image,show ({0,1,2,3} : Finset ℕ).image ac = {0,1,4,5} by decide]
    omega
  obtain ⟨m05,m14⟩ := ((q.perm sym_ac).alternatives ac4).resolve_right fun g => by
    have le := (grid g B).2.1
    rw [image,image,show ({0,1,2,3} : Finset ℕ).image ac = {0,1,4,5} by decide,
      show ({0,1} : Finset ℕ).image ac = {0,1} by decide] at le
    omega
  have bc4 : 4 ≤ lines B (p ∘ bc) {0,1,2,3} := by
    rw [image,show ({0,1,2,3} : Finset ℕ).image bc = {2,3,4,5} by decide]
    omega
  obtain ⟨m25,m34⟩ := ((q.perm sym_bc).alternatives bc4).resolve_right fun g => by
    have le := (grid g B).2.1
    rw [image,image,show ({0,1,2,3} : Finset ℕ).image bc = {2,3,4,5} by decide,
      show ({0,1} : Finset ℕ).image bc = {2,3} by decide] at le
    omega
  have := q.high m34 m14 m05 m25
  omega

def Twin (p : ℕ → Finset α) : Prop :=
  gridPairs (p 0) (p 1) (p 2) (p 3) ∧ gridPairs (p 0) (p 1) (p 4) (p 5)

theorem twin (w : gridPairs (p 0) (p 1) (p 2) (p 3)) :
    Twin p ∨ Twin (p ∘ ab) := by
  rcases (q.perm sym_ac).alternatives (q.perm sym_ac).span with ⟨m05,m14⟩|g
  · rcases (q.perm sym_bc).alternatives (q.perm sym_bc).span with ⟨m25,m34⟩|g
    · have := q.high m34 m14 m05 m25
      have := (grid w B).1
      omega
    obtain ⟨a,b,c,d,h₀,h₁,h₂,h₃⟩ := w
    exact Or.inr ⟨⟨d,b,c,a,by exact h₂.trans (pair_comm ..),by exact h₃.trans (pair_comm ..),
      by exact h₀.trans (pair_comm ..),by exact h₁.trans (pair_comm ..)⟩,g⟩
  exact Or.inl ⟨w,g⟩

theorem letters (w : Twin p) :
    ∃ a b c d e : α, rank B {a,b,c,d,e} = 5 ∧
      p 0 = {a,b} ∧ p 1 = {a,c} ∧ p 2 = {b,d} ∧ p 3 = {c,d} ∧
      p 4 = {b,e} ∧ p 5 = {c,e} := by
  obtain ⟨⟨a,b,c,d,h₀,h₁,h₂,h₃⟩,⟨u,v,z,e,k₀,k₁,h₄,h₅⟩⟩ := w
  have ua : u = a := by
    by_contra ne
    have ub : u = b := (mem_insert.mp (show u ∈ ({a,b} : Finset α) from
      (k₀.symm.trans h₀) ▸ mem_insert_self _ _)).resolve_left ne |> mem_singleton.mp
    have uc : u = c := (mem_insert.mp (show u ∈ ({a,c} : Finset α) from
      (k₁.symm.trans h₁) ▸ mem_insert_self _ _)).resolve_left ne |> mem_singleton.mp
    exact absurd (q.diff (by decide : 0 ∈ rim) (by decide : 1 ∈ rim)
      (by rw [h₀,h₁,←ub,←uc])) (by decide)
  subst u
  have eq : ∀ x y : α, ({a,x} : Finset α) = {a,y} → x = y := by
    intro x y h
    have h₁ := show x ∈ ({a,y} : Finset α) by rw [←h];simp
    have h₂ := show y ∈ ({a,x} : Finset α) by rw [h];simp
    simp at h₁ h₂
    grind
  have := eq v b (k₀.symm.trans h₀)
  subst v
  have := eq z c (k₁.symm.trans h₁)
  subst z
  refine ⟨a,b,c,d,e,?_,h₀,h₁,h₂,h₃,h₄,h₅⟩
  have low := q.total
  have sub : rim.biUnion p ⊆ {a,b,c,d,e} := by
    rw [show rim = {0,1,2,3,4,5} by decide]
    simp only [biUnion_insert,singleton_biUnion,h₀,h₁,h₂,h₃,h₄,h₅]
    simp only [subset_iff,mem_union,mem_insert,mem_singleton]
    tauto
  have lower := low.trans (rank_mono B sub)
  have := rank_card B {a,b,c,d,e}
  have := card_insert_le a {b,c,d,e}
  have := card_insert_le b {c,d,e}
  have := card_insert_le c {d,e}
  have := card_le_two (a:=d) (b:=e)
  omega

end JSP621.Score.Board
