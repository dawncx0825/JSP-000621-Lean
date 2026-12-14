module
public import JSP621.HardTriple

/-! A common prescription premise for every smaller admissible system.
The mixed profile is excluded using a size bound alone, even if the
smaller system was obtained by introducing new edges. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H B : System α}

def Joint (H : System α) : Prop :=
  ∀ K : System α, ClassQ K → size K < size H →
    ∀ Q, Step K K Q → gap K Q = 1 → ThreeBlocks K Q Prod.snd

theorem Joint.no_boundary (j : Joint H) (h : FirstQ H) (cl : ClassQ B) (sz : size B ≤ size H) :
    ¬ HasThreeBoundary B := by
  rintro ⟨A,s,K,a,P,Q,D,u⟩
  have le := (size_sub s).trans sz
  have ca := cl.sub s
  by_cases ch : ChargedThree Q D
  · obtain ⟨b,c,d,p,q,r,_,_,_,_,_,_,bad,_,_⟩ := u.hard_three ch
    have yes := j K (ca.sub u.cut.strict.1) ((size_strict u.cut.strict).trans_le le)
      Q bad.st bad.eq
    exact bad.bad (yes _ bad.ha _ bad.hb _ bad.hc bad.ab bad.ac bad.bc
      _ bad.atA _ bad.atB _ bad.atC)
  obtain ⟨b,f,m⟩ := u.geometry (u.mixed_without_charged ch)
  exact m.impossible_of_size h ca le

theorem Joint.blank (j : Joint H) (h : FirstQ H) : Blank H := by
  by_contra neg
  obtain ⟨B,s,K,a,P,Q,D,u,_⟩ := h.positive_triple neg
  exact j.no_boundary h h.cl le_rfl ⟨B,s,K,a,P,Q,D,u⟩
end JSP621.Score
