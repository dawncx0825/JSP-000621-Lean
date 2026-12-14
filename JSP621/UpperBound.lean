module

public import JSP621.Definitions
public import OPL.Erdos757.FiveNinths

@[expose] public section

namespace JSP621
theorem upper : sSup {c | Erdos757.IsAdmissible c} ≤ (5 / 9 : ℝ) :=
  OpenProblemsLab.E757.FiveNinths.sSup_le_five_ninths
end JSP621
