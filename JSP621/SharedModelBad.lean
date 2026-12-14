module
public import JSP621.SharedModelRigid
public import JSP621.SharedIntact

/-! An admissible shared-row fold would have a single exceptional
intact block. Both geometries of the opposite side exclude it. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}

theorem bad (a : SharedFrame N A g) (first : FirstQ H) (sz : size N ≤ size H)
    (val : value unitCost N = 3) (q : Joined N A g) (safe : Safe N A g)
    (rob : Robust N) : ¬ ClassQ (Five.model N A g) :=
  a.bad_of_no_intact first sz val q rob (fun cl _ => a.model_no_intact safe cl)

end JSP621.Score.SharedFrame
