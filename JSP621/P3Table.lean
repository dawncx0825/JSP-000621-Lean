module
public import JSP621.CubicLinks

/-! Only interior labels of base degree at most two can meet the removed
star. The resulting tables also work when the two labels of a trace lie
in a common base edge, so the transfer requires no separate test for this.
-/
@[expose] public section
namespace JSP621.Block
open Finset

def lowParts (b : Fin 3) : Finset (Finset ℕ) :=
  let W := interior.filter fun i => degree b i ≤ 2
  W.powersetCard 1 ∪ W.powersetCard 2

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem low_three : ∀ b : Fin 3, degree b 8 ≤ 3 →
    ∀ L ∈ (lowParts b).powersetCard 3, feasible b L := by
  decide +kernel

theorem low_double : ∀ b : Fin 3, degree b 8 ≤ 3 →
    ∀ L ∈ (lowParts b).powersetCard 2,
      (∀ P ∈ L, P.card = 2) → realizes b L ∅ := by
  decide +kernel

end JSP621.Block
