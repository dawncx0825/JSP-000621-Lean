module
public import JSP621.TwoCases
public import JSP621.MarkPair
public import JSP621.TripleClose

/-! Close the joint prescription and eliminate the positive-packing case. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H : System α}

theorem FirstQ.joint (h : FirstQ H) : Joint H :=
  h.joint_of_pair (by intro K O f;exact h.marked_pair)

theorem FirstQ.no_positive (h : FirstQ H) : ¬ PositiveCase H := by
  rintro ⟨B,s,K,a,P,Q,D,u,_⟩
  exact h.joint.no_boundary h h.cl le_rfl ⟨B,s,K,a,P,Q,D,u⟩

theorem FirstQ.terminal_only (h : FirstQ H) : TerminalCase H :=
  h.two_cases.resolve_left h.no_positive

end JSP621.Score
