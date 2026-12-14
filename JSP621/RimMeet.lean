module
public import JSP621.RimHigh
public import JSP621.GridSeparate
public import JSP621.CleanColumn

/-! Passing from the failure tests to the clean column. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction FiveFrame Exterior
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}

namespace FiveHost
local notation "P" => offPair N A g
variable (h : FiveHost H N A) (a : FiveFrame N A g) (single : doubles N A g = ∅)
  (deg4 : ∀ x ∈ verts N, x ∉ verts A → deg N x ≤ 4)
include h a single deg4

theorem no_twin (w : Board.Twin P) : False := by
  obtain ⟨u,b,c,d,e,r,p₀,p₁,p₂,p₃,p₄,p₅⟩ := (h.board a single).letters w
  obtain ⟨d₁,d₂⟩ := a.grid_build h single deg4 r p₀ p₁ p₂ p₃ p₄ p₅
  exact a.no_rectangle single p₀ d₁ d₂

theorem meet : Meet (del N (verts A)) (P 0) (P 3) := by
  have q := h.board a single
  rcases q.alternatives q.span with ⟨m,_⟩|w
  · exact m
  rcases q.twin w with e|e
  · exact (h.no_twin a single deg4 e).elim
  obtain ⟨lab,perm⟩ := Board.sym_ab
  have zero := image_eq_empty.mp ((doubles_map N A g lab perm).trans single)
  exact (h.no_twin (a.relabel lab perm) zero deg4 e).elim

theorem column : ∃ l, CleanColumn N A l := by
  refine h.clean a single ?_
  intro σ lab perm
  have zero := image_eq_empty.mp ((doubles_map N A g lab perm).trans single)
  have m := h.meet (a.relabel lab perm) zero deg4
  simpa only [offPair,armAt,Function.comp_apply] using m

end FiveHost
end JSP621.Score
