module
public import JSP621.P3Saturated
public import JSP621.TerminalEssential

/-! Essential points are subcubic even if the whole system fails
admissibility. At a cubic point with a low neighbour the deletion
is critical, has value two and loses just that point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G N K : System α} {T : Finset α}
  {x : α} {c : System α → ℕ}

theorem EssentialHost.subcubic (h : EssentialHost N x) (hx : x ∈ verts N) :
    deg N x ≤ 3 := by
  by_contra! high
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical h.adm.edges_nonempty
  obtain ⟨c,d⟩ := h.cut hx high.le hk tk ck
  have := d.degree
  have := (d.toP3 (Or.inl (by omega))).clean_at h.toEssentialStage hx h.rob
  omega

theorem EssentialHost.low_cut (h : EssentialHost N x) (hx : x ∈ verts N)
    (dx : deg N x = 3) (low : NearLow N x) (hk : K ⊆ del N {x})
    (tk : tau K = tau (del N {x})) (ck : Critical K) : K = del N {x} := by
  obtain ⟨c,d⟩ := h.cut hx dx.ge hk tk ck
  exact ((d.toP3 (Or.inr ⟨dx,low⟩)).clean_at h.toEssentialStage hx h.rob).2.1

theorem EssentialHost.clean (h : EssentialHost N x) (hx : x ∈ verts N)
    (dx : deg N x = 3) (low : NearLow N x) :
    Critical (del N {x}) ∧ value unitCost (del N {x}) = 2 ∧
    verts N \ verts (del N {x}) = {x} ∧ (incidences N (del N {x})).card = 6 ∧
    ∃ c, P3Cut N x (del N {x}) c ∧ (∑ C ∈ comps (del N {x}), c C) ≤ 2 := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical h.adm.edges_nonempty
  obtain ⟨c,d⟩ := h.cut hx dx.ge hk tk ck
  have p := d.toP3 (Or.inr ⟨dx,low⟩)
  obtain ⟨_,rfl,_,cnt,val⟩ := p.clean_at h.toEssentialStage hx h.rob
  exact ⟨ck,val,d.lost,by simpa [dx] using d.pos,c,p,cnt⟩

theorem TerminalTriple.low_essential (a : TerminalTriple H G T) (first : FirstQ H)
    (rob : Robust (insert T G)) (ok : ClassQ (del (insert T G) {x}))
    (hx : x ∈ verts (insert T G)) (dx : deg (insert T G) x = 3) (low : NearLow (insert T G) x) :
    Critical (del (insert T G) {x}) ∧ value unitCost (del (insert T G) {x}) = 2 ∧
      (Connected (del (insert T G) {x}) ∨ Merge.Cross (insert T G) x) := by
  obtain ⟨cc,val,-⟩ := (a.host first rob ok).clean hx dx low
  exact ⟨cc,val,a.after_essential x ok dx cc⟩

end JSP621.Score
