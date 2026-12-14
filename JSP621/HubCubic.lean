module
public import JSP621.HubPlain
public import JSP621.SharedDouble
public import JSP621.SharedExtra

/-! Cubicity of the centre in the last obstruction of Liu §15.1. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α} {g : ℕ → α}

theorem SharedRow.hub_cubic (d : SharedRow H G A D T g) (sm : SharedInd (insert T G) T)
    (up : deg (insert T G) (g 6) ≤ 4) : deg (insert T G) (g 6) = 3 := by
  have lo : 3 ≤ deg (insert T G) (g 6) :=
    d.high (d.on (by decide : 0 ∈ ({0,2,4} : Finset ℕ))) (d.sub d.spokes.1) (by simp) (by simp)
  by_contra bad
  have four : deg (insert T G) (g 6) = 4 := by omega
  obtain ⟨K,S,c,k⟩ := d.reduce sm d.hub.2 four.ge
  have more := d.hub_more k four
  have many : 5 ≤ (insert T G \ K).card := by
    have := card_le_card k.sub
    have := card_eq_card_del_add_deg (insert T G) (g 6)
    have := card_sdiff_add_card_eq_card (k.sub.trans (del_subset _ _))
    by_contra! low
    exact d.hub_plain k four (by omega)
  rcases k.base with ⟨⟨Q,q,le,pos,tie⟩,one⟩|⟨ex,two⟩
  · exact d.hub_normal k sm more many q le pos tie one
  obtain ⟨j,Y,only,cap⟩ := d.extra_piece k ex two more many
  exact d.no_double k four ex (d.hub_distinct k ex.2.1) j only cap

end JSP621.Score
