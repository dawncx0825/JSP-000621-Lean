module
public import JSP621.HubClosed
public import JSP621.HubExternal
public import JSP621.HubNormal

/-! Centre deletion with no additional lost edges. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S Y : System α} {T E : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "R" => ({g 1,g 3,g 5} : Finset α)
variable (d : SharedRow H G A D T g) (k : SharedCost (insert T G) K S T (g 6) c)
include d k

theorem hub_distinct (cp : Copy S) : verts S ∩ verts A = T := by
  have ne : A ≠ S := by
    intro eq
    have vh := verts_mono (isClosedIn_of_mem_comps k.special).1 (eq ▸ d.hub.1)
    rw [k.support] at vh
    exact (mem_erase.mp vh).1 rfl
  exact (inter_comm _ _).trans (d.cp.overlap cp d.tr d.first d.rob d.sub
    (d.hub_sub k).1 ne).2.1

private theorem hub_row_count (cy : Y ∈ comps K) (py : R ∈ Y) :
    3 ≤ (incidences N Y).card := by
  have ry : R ⊆ verts Y := fun _ h => mem_verts_of_mem py h
  have all : ∀ e ∈ A, g 6 ∈ e → e ∈ N \ Y := by
    intro e he x
    exact mem_sdiff.mpr ⟨d.sub he,fun ey => disjoint_singleton_right.mp
      (mem_filter.mp (k.sub ((isClosedIn_of_mem_comps cy).1 ey))).2 x⟩
  have pts : ∀ x ∈ R, 1 ≤ deg (N \ Y) x := by
    intro x hx
    apply one_le_deg
    rw [mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_verts_of_mem (all _ d.spokes.1 (by simp)) (by simp)
    · exact mem_verts_of_mem (all _ d.spokes.2.1 (by simp)) (by simp)
    exact mem_verts_of_mem (all _ d.spokes.2.2.1 (by simp)) (by simp)
  have n := sum_le_sum pts
  rw [sum_const,smul_eq_mul,mul_one,d.tr.linear.card3 _ (d.sub d.spokes.2.2.2),
    ←incidence_degree] at n
  exact n.trans (card_le_card (positions_subset _ ry))

theorem hub_plain (four : deg N (g 6) = 4) (r : (N \ K).card = 4) : False := by
  have eq : K = del N {g 6} := by
    have := card_eq_card_del_add_deg N (g 6)
    have := card_sdiff_add_card_eq_card (k.sub.trans (del_subset _ _))
    exact eq_of_subset_of_card_le k.sub (by omega)
  obtain ⟨Y,cy,py⟩ := mem_biUnion.mp (show R ∈ (comps K).biUnion id by
    rw [biUnion_comps (d.kn k),eq]; exact d.hub_row)
  change R ∈ Y at py
  have both := d.hub_only k four eq cy py
  have val := value_sum unitCost (d.kn k)
  have low := k.lower
  have bound := positions_bound N K
  have lost := d.hub_lost k
  have normal : 6 * value unitCost S ≤ 2 * ((incidences N S).card : ℤ) + 6 := by
    rcases k.base with ⟨⟨Q,q,le,pos,_⟩,_⟩|⟨ex,_⟩
    · exact d.hub_bound k q le pos
    obtain ⟨e,he,h6,_⟩ := d.hub_star four
    have en : e ∈ N \ K := mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun ek =>
      disjoint_singleton_right.mp (mem_filter.mp (k.sub ek)).2 h6⟩
    have out : R ∉ S := by
      intro h
      have h1 : g 1 ∈ verts S := mem_verts_of_mem h (by simp)
      exact d.spoke_row (d.hub_distinct k ex.2.1 ▸
        mem_inter.mpr ⟨h1,d.label.vertex (by decide)⟩)
    have dis : Disjoint e T := disjoint_left.mpr fun x xe xt => by
      have hh : g 6 ∈ e ∩ verts A := mem_inter.mpr ⟨h6,d.hub.1⟩
      rw [(d.tip he xt xe).2,mem_singleton] at hh
      exact d.hub.2 (hh.symm ▸ xt)
    exact (d.hub_external k ex.2.1 en dis (d.hub_outer k four eq out he h6)).elim
  rw [both] at bound val
  by_cases ny : Y = S
  · subst Y
    rw [pair_eq_singleton,sum_singleton] at bound val
    omega
  have link := d.hub_row_count k cy py
  rw [sum_pair (Ne.symm ny)] at bound val
  obtain ⟨ca,slot,sharp,_⟩ := k.ordinary _ (mem_erase.mpr ⟨ny,cy⟩)
  have few := d.hub_more k four
  have two : c Y = 2 := by omega
  rw [two] at slot
  exact d.hub_slots k four eq cy py ny slot

end JSP621.Score.SharedRow
