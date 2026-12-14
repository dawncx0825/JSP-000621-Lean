module
public import JSP621.RimBoard

/-! Excluding low rank on two columns. The tests on the other columns
need only rank inequalities and generation at the two remaining arms. -/
@[expose] public section
namespace JSP621.Score.Board
open E757 PA757 Finset Block Obstruction Exterior FiveFrame
variable {α : Type*} [DecidableEq α] {B : System α} {p : ℕ → Finset α}
  {a b c d : ℕ}
local notation "R" => (lines B p)

def flip : ℕ → ℕ
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | i => i

def ac : ℕ → ℕ
  | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | i => i

def bc : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1 | i => i

def ab : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | i => i

def Sym (σ : ℕ → ℕ) : Prop := Label five five σ ∧ rim.image σ = rim

theorem sym_flip : Sym flip := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, flip i = flip j → i = j := by decide
  refine ⟨⟨?_,by decide⟩,by decide⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => inj i hi j hj

theorem sym_ac : Sym ac := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, ac i = ac j → i = j := by decide
  refine ⟨⟨?_,by decide⟩,by decide⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => inj i hi j hj

theorem sym_bc : Sym bc := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, bc i = bc j → i = j := by decide
  refine ⟨⟨?_,by decide⟩,by decide⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => inj i hi j hj

theorem sym_ab : Sym ab := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, ab i = ab j → i = j := by decide
  refine ⟨⟨?_,by decide⟩,by decide⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => inj i hi j hj

theorem alternate (s : testColumns B p a b c d) (t : testColumns B p b a d c)
    (l : 4 ≤ R {a,b,c,d}) (u : 3 ≤ R {a,b,c}) (v : 3 ≤ R {b,c,d})
    (w : 3 ≤ R {a,b,d}) (x : 3 ≤ R {a,c,d}) :
    (Meet B (p a) (p d) ∧ Meet B (p b) (p c)) ∨ gridPairs (p a) (p b) (p c) (p d) := by
  have e : ({b,a,d,c} : Finset ℕ) = {a,b,c,d} := by ext; simp; tauto
  have f : ({b,a,d} : Finset ℕ) = {a,b,d} := by ext; simp; tauto
  have g : ({a,d,c} : Finset ℕ) = {a,c,d} := by ext; simp; tauto
  unfold testColumns at t
  rw [e,f,g] at t
  rcases s with m|h|h|h|h
  · rcases t with n|h|h|h|h
    · exact Or.inl ⟨m,n⟩
    · omega
    · omega
    · omega
    exact Or.inr h.swap
  · omega
  · omega
  · omega
  exact Or.inr h

variable (q : Board B p)
include q

theorem perm {σ : ℕ → ℕ} (s : Sym σ) : Board B (p ∘ σ) := q.relabel s.1 s.2

theorem choice (l : 4 ≤ R {0,1,2,3}) (u : 3 ≤ R {0,1,2}) (v : 3 ≤ R {1,2,3})
    (w : 3 ≤ R {0,1,3}) (x : 3 ≤ R {0,2,3}) :
    (Meet B (p 0) (p 3) ∧ Meet B (p 1) (p 2)) ∨ gridPairs (p 0) (p 1) (p 2) (p 3) :=
  alternate (a:=0) (b:=1) (c:=2) (d:=3) q.entry (q.perm sym_flip).entry l u v w x

theorem left (l : 4 ≤ R {0,1,4,5}) (u : 3 ≤ R {0,1,4}) (v : 3 ≤ R {1,4,5})
    (w : 3 ≤ R {0,1,5}) (x : 3 ≤ R {0,4,5}) :
    (Meet B (p 0) (p 5) ∧ Meet B (p 1) (p 4)) ∨ gridPairs (p 0) (p 1) (p 4) (p 5) :=
  alternate (a:=0) (b:=1) (c:=4) (d:=5) (q.perm sym_ac).entry ((q.perm sym_ac).perm sym_flip).entry l u v w x

theorem right (l : 4 ≤ R {2,3,4,5}) (u : 3 ≤ R {2,3,4}) (v : 3 ≤ R {3,4,5})
    (w : 3 ≤ R {2,3,5}) (x : 3 ≤ R {2,4,5}) :
    (Meet B (p 2) (p 5) ∧ Meet B (p 3) (p 4)) ∨ gridPairs (p 2) (p 3) (p 4) (p 5) :=
  alternate (a:=2) (b:=3) (c:=4) (d:=5) (q.perm sym_bc).entry ((q.perm sym_bc).perm sym_flip).entry l u v w x

theorem four {I : Finset ℕ} (s : I ⊆ rim) (c : I.card = 4) : 3 ≤ R I := by
  have := q.lower I s
  omega

theorem zero : 0 ≤ R ∅ := by
  simpa [lines] using q.base

set_option maxHeartbeats 1200000 in
theorem triple : 3 ≤ R {0,1,2} := by
  by_contra! low
  have t := q.total
  have r₀ := q.one (i:=0) (by decide)
  have r₁ := q.one (i:=1) (by decide)
  have r₂ := q.one (i:=2) (by decide)
  have r₃ := q.one (i:=3) (by decide)
  have r₄ := q.one (i:=4) (by decide)
  have r₅ := q.one (i:=5) (by decide)
  have s := submod B p
  have l : 5 ≤ R {2,3,4,5} := by
    have := s {0,1,2} {2,3,4,5} rim {2} (by decide) (by decide)
    omega
  have m := q.right (by omega) (by
    have := s {2,3,4} {5} {2,3,4,5} ∅ (by decide) (by decide)
    have := q.zero
    omega) (by
    have := s {3,4,5} {2} {2,3,4,5} ∅ (by decide) (by decide)
    have := q.zero
    omega) (by
    have := s {2,3,5} {4} {2,3,4,5} ∅ (by decide) (by decide)
    have := q.zero
    omega) (by
    have := s {2,4,5} {3} {2,3,4,5} ∅ (by decide) (by decide)
    have := q.zero
    omega)
  obtain ⟨m25,m34⟩ := m.resolve_right fun g => by have := (grid g B).1; omega
  have r : 4 ≤ R {0,1,4,5} := by
    have r34 := m34.le
    rw [←pair B p] at r34
    have := s {0,1,4,5} {0,1,2} {0,1,2,4,5} {0} (by decide) (by decide)
    have := s {0,1,2,4,5} {3,4} rim {4} (by decide) (by decide)
    omega
  have x := q.left r (by
    have := s {0,1,4} {0,1,2} {0,1,2,4} {0} (by decide) (by decide)
    have := q.four (I:={0,1,2,4}) (by decide) (by decide)
    omega) (by
    have := s {1,4,5} {0,1,2} {0,1,2,5} {1} (by decide) (by decide)
    have := q.four (I:={0,1,2,5}) (by decide) (by decide)
    omega) (by
    have := s {0,1,5} {0,1,2} {0,1,2,5} {0} (by decide) (by decide)
    have := q.four (I:={0,1,2,5}) (by decide) (by decide)
    omega) (by
    have := s {0,4,5} {0,1,2} {0,1,2,4} {0} (by decide) (by decide)
    have := q.four (I:={0,1,2,4}) (by decide) (by decide)
    omega)
  obtain ⟨m05,m14⟩ := x.resolve_right fun g => by
    have := (grid g B).2.1
    have := mono B p (show ({0,1} : Finset ℕ) ⊆ {0,1,2} by decide)
    omega
  have := q.high m34 m14 m05 m25
  have := s {0,1,2} {3} {0,1,2,3} ∅ (by decide) (by decide)
  have := q.zero
  omega

end JSP621.Score.Board
