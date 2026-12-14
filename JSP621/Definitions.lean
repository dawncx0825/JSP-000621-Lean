import OPL.Erdos757.Statement

namespace Erdos757

noncomputable def erdos_757.answer : ℝ := 5 / 9

/-- Exact Formal Conjectures question, with the numerical answer fixed. -/
def Target : Prop := erdos_757.answer = sSup {c | IsAdmissible c}

end Erdos757
