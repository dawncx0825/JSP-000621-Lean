module
public import JSP621.DuoFinish
public import JSP621.Frontier

/-! There are no unscored first failures of value at least three.
In particular a counterexample to the original exact equality must
give either a positive packing or a value-two leaf obstruction. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α}

theorem FirstQ.two_cases (h : FirstQ H) : PositiveCase H ∨ TerminalCase H := by
  rcases h.frontier with pos|tab|cub
  · exact Or.inl pos
  · exact Or.inr tab
  exact (Merge.no_three h cub.1 cub.2.1).elim

theorem two_cases_of_failure (neg : ¬ Erdos757.Target) :
    ∃ H : System ℝ, FirstQ H ∧ (PositiveCase H ∨ TerminalCase H) := by
  obtain ⟨H,h⟩ := firstQ_of_failure neg
  exact ⟨H,h,h.two_cases⟩

theorem target_of_two_cases
    (pos : ∀ H : System ℝ, FirstQ H → PositiveCase H → False)
    (tab : ∀ H : System ℝ, FirstQ H → TerminalCase H → False) :
    Erdos757.Target := by
  by_contra neg
  obtain ⟨H,h,alt⟩ := two_cases_of_failure neg
  exact alt.elim (pos H h) (tab H h)

end JSP621.Score
