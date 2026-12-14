module
public import JSP621.LowThree
public import JSP621.TerminalLow

/-! Liu §9. In the circuit-only case each circuit vertex is essential,
so all are subcubic in the host. A cubic one cannot be adjacent to a
low vertex, including low vertices outside the circuit. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H N G C : System α} {T : Finset α} {v : α}

theorem Circuit.essential (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G)) (hv : v ∈ verts C) :
    ClassQ (del (insert T G) {v}) := by
  have cl : InA (insert T G) := ⟨a.linear,f⟩
  have sub := del_subset (insert T G) {v}
  refine ⟨cl.mono sub,?_,q.mono sub⟩
  by_contra bad
  obtain ⟨D,d⟩ := exists_circuit bad
  have d' : Circuit (insert T G) D := ⟨d.sub.trans sub,d.ne,d.bad,d.minimal⟩
  have sd : C ⊆ del (insert T G) {v} := by rw [a.circuit_unique c d'];exact d.sub
  exact disjoint_left.mp (disjoint_verts_del _ _) (verts_mono sd hv) (mem_singleton_self _)

theorem EssentialHost.no_low_on (h : EssentialHost N v) (first : FirstQ H)
    (small : size N < size H) (ok : ClassQ (del N {v})) (dv : deg N v = 3)
    (co : Connected (del N {v})) (free : F7Free N)
    (sub : C ⊆ N) (hv : v ∈ verts C) (lo : ∀ z ∈ verts C, deg N z ≤ 3)
    (supp : verts (del C {v}) = (verts C).erase v) (co' : Connected (del C {v})) :
    ¬ NearLow N v := by
  intro low
  obtain ⟨k,g,d⟩ := h.near_base dv (verts_mono sub hv) low co
  have miss := h.no_missing first small ok dv d
  rcases d.classification miss with six|three
  · exact d.six_false six free
  exact d.three_false miss three sub hv lo supp co'

theorem Circuit.no_near_low (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (rob : Robust (insert T G)) (hv : v ∈ verts C)
    (dv : deg (insert T G) v = 3) : ¬ NearLow (insert T G) v := by
  intro low
  have ok := c.essential a f q hv
  have h := a.host first rob ok
  have crit := (h.clean (verts_mono c.sub hv) dv low).1
  have co := (c.spans a ok dv).connected h.co h.hn h.cr dv crit
  have lo : ∀ z ∈ verts C, deg (insert T G) z ≤ 3 := fun z hz =>
    (a.host first rob (c.essential a f q hz)).subcubic (verts_mono c.sub hz)
  obtain ⟨supp,co'⟩ := c.after_delete a hv ((E757.deg_mono c.sub v).trans dv.le)
  exact h.no_low_on first (by have := a.small;omega) ok dv co f c.sub hv lo supp co' low

end JSP621.Score
