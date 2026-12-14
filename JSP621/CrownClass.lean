module
public import JSP621.CrownLift

/-! The centered expansion is admissible as soon as its two
central pairs are not covered by any old ordinary edge. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G : System α}

theorem closed (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hc : ClassQ G) (nab : ∀ e ∈ G, g 3 ∈ e → g 4 ∉ e)
    (nac : ∀ e ∈ G, g 3 ∈ e → g 5 ∉ e) : ClassQ (swap g G) := by
  let F : Finset α := {g 0,g 3,g 4}
  let J : Finset α := {g 1,g 3,g 5}
  have nx : g 0 ∉ verts G := disjoint_left.mp hd (by simp [row])
  have ny : g 1 ∉ verts G := disjoint_left.mp hd (by simp [row])
  have nz : g 2 ∉ verts G := disjoint_left.mp hd (by simp [row])
  have lim : ∀ (e : Finset α) (x c v : α), x ∉ e → (c ∈ e → v ∉ e) →
      (e ∩ {x,c,v}).card ≤ 1 := by
    intro e x c v nx m
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_inter,mem_insert,mem_singleton] at hi hj
    grind
  have first : ClassQ (insert J G) := by
    apply hc.add_leaf ny (show g 1 ∈ J by simp [J]) (by simp [J,hg.eq_iff])
    exact fun e he => lim e _ _ _ (fun h => ny (mem_verts_of_mem he h)) (nac e he)
  have second : ClassQ (insert F (insert J G)) := by
    apply first.add_leaf (show g 0 ∉ verts (insert J G) by simp [verts_insert,J,nx,hg.eq_iff])
      (by simp [F]) (by simp [F,hg.eq_iff])
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact lim _ _ _ _ (by simp [J,hg.eq_iff]) (by simp [J,hg.eq_iff])
    exact lim e _ _ _ (fun h => nx (mem_verts_of_mem he h)) (nab e he)
  rw [swap_eq]
  apply second.add_leaf (show g 2 ∉ verts (insert F (insert J G)) by
    simp [verts_insert,J,F,nz,hg.eq_iff]) (by simp) (by simp [hg.eq_iff])
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact lim _ _ _ _ (by simp [F,hg.eq_iff]) (by simp [F,hg.eq_iff])
  rcases mem_insert.mp he with rfl|he
  · exact lim _ _ _ _ (by simp [J,hg.eq_iff]) (by simp [J,hg.eq_iff])
  exact lim e _ _ _ (fun h => nz (mem_verts_of_mem he h))
    (fun h => (nx (mem_verts_of_mem he h)).elim)

end JSP621.Crown
