module
public import JSP621.SharedHub
public import JSP621.SharedReserve

/-! If there is no additional deletion, the three spokes reach only
the components carrying the rows. A third component would have just
one possible link. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S Y : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "R" => ({g 1,g 3,g 5} : Finset α)

theorem hub_only (d : SharedRow H G A D T g) (k : SharedCost N K S T (g 6) c)
    (four : deg N (g 6) = 4) (eq : K = del N {g 6}) (cy : Y ∈ comps K)
    (py : R ∈ Y) : comps K = {S,Y} := by
  refine Subset.antisymm ?_ (insert_subset k.special (singleton_subset_iff.mpr cy))
  intro C hc
  by_contra bad
  simp only [mem_insert,mem_singleton,not_or] at bad
  have ds := disjoint_verts_of_comps hc k.special bad.1
  have dy := disjoint_verts_of_comps hc cy bad.2
  have one := (k.ordinary C (mem_erase.mpr ⟨bad.1,hc⟩)).1
  have strict := d.matching_at k {C} (singleton_subset_iff.mpr hc) (singleton_nonempty _)
  rw [sum_singleton,singleton_biUnion] at strict
  obtain ⟨E,_,_,star⟩ := d.hub_star four
  have sub : links N C ⊆ {E} := by
    intro e he
    obtain ⟨en,nk⟩ := mem_sdiff.mp (surviving_links N K (mem_biUnion.mpr ⟨C,hc,he⟩))
    have xe : g 6 ∈ e := by
      by_contra miss
      exact nk (eq.symm ▸ mem_del_of_not_mem en miss)
    have ee : e ∈ (N).filter (g 6 ∈ ·) := mem_filter.mpr ⟨en,xe⟩
    rw [star,mem_insert,mem_insert,mem_insert] at ee
    obtain ⟨x,hx⟩ := (mem_filter.mp he).2
    obtain ⟨ex,cx⟩ := mem_inter.mp hx
    have ck := verts_mono (isClosedIn_of_mem_comps hc).1 cx
    rw [k.support] at ck
    have no : x ∉ insert (g 6) (T ∪ R) := by
      rw [mem_insert,mem_union,not_or,not_or]
      exact ⟨(mem_erase.mp ck).1,fun xt => disjoint_left.mp ds cx (mem_verts_of_mem k.ts xt),
        fun xr => disjoint_left.mp dy cx (mem_verts_of_mem py xr)⟩
    rw [d.row] at no
    rcases ee with rfl|rfl|rfl|he'
    all_goals first | exact he' | simp only [mem_insert,mem_singleton,mem_union] at ex no; tauto
  have := card_le_card sub
  rw [card_singleton] at this
  omega

end JSP621.Score.SharedRow
