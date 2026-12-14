module
public import JSP621.PortOuter

/-! Choose a pair of arms with the same availability status. This
is purely a two-colouring of the three circuit ports. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {N C : System α} {f l : Finset α} {r s t : α}

theorem CubicShell.select (d : CubicShell N C) :
    ∃ r s t f l, PortCut N C r s t f l ∧ (feasible (outside N C) f ↔ feasible (outside N C) l) := by
  obtain ⟨x,y,z,xy,xz,yz,h⟩ := card_eq_three.mp d.count
  obtain ⟨e,⟨ea,xe⟩,_⟩ := d.arm_at (show x ∈ ports N C by rw [h];simp)
  obtain ⟨f,⟨fa,yf⟩,_⟩ := d.arm_at (show y ∈ ports N C by rw [h];simp)
  obtain ⟨l,⟨la,zl⟩,_⟩ := d.arm_at (show z ∈ ports N C by rw [h];simp)
  by_cases fl : feasible (outside N C) f ↔ feasible (outside N C) l
  · exact ⟨x,y,z,f,l,⟨d,xy,xz,yz,h,fa,la,yf,zl⟩,fl⟩
  by_cases el : feasible (outside N C) e ↔ feasible (outside N C) l
  · exact ⟨y,x,z,e,l,⟨d,xy.symm,yz,xz,by rw [h,insert_comm],ea,la,xe,zl⟩,el⟩
  refine ⟨z,x,y,e,f,⟨d,xz.symm,yz.symm,xy,?_,ea,fa,xe,yf⟩,by tauto⟩
  rw [h,pair_comm y z,insert_comm]

theorem PortCut.unavailable_false {H : System α} (a : PortCut N C r s t f l)
    (first : FirstQ H) (sz : size N < size H) (cl : ClassQ (del N {r}))
    (cr : Critical N) (co : Connected N) (rob : Robust N)
    (cj : Critical (del N {r})) (dj : Connected (del N {r}))
    (val : value unitCost (del N {r}) = 2) (lost : verts N \ verts (del N {r}) = {r})
    (lo : -7 ≤ ambient (outside N C) (verts N \ verts C))
    (af : ¬ feasible (outside N C) f) (al : ¬ feasible (outside N C) l)
    (low : tau (del C {r}) + tau (outside N C) < tau (del N {r})) : False := by
  obtain ⟨bd,cost⟩ := a.unavailable_bound first sz cl cr co rob af al lo
  have up := union_bound (show ∀ e ∈ del C {r} ∪ insert f (insert l (outside N C)), e.Nonempty
    by rw [a.shape];exact cl.1.edges_nonempty)
  rw [a.shape,cost] at up
  have tot := a.totals val lost (by omega)
  have := a.xvalue first cr co rob sz.le cl cj dj
  omega

end JSP621.Score
