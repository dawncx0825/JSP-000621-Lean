module
public import JSP621.DegreeChoice
public import JSP621.RimMeet
public import JSP621.TerminalCore

/-! The degree bound at potential two and its application to all
exterior points of a terminal five-edge obstruction. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G K C A : System α} {x y t : α}
  {c : System α → ℕ} {T f l : Finset α} {g : ℕ → α}

namespace DegreeCut
variable (d : DegreeCut H K x c)
include d

theorem one_off (hc : C ∈ comps K) (one : c C = 1) {p : Position α}
    (hp : p ∈ incidences H C) (joint : ∀ y ∈ verts C, CanPrescribe C {p.2,y}) : False := by
  have he : p.1 ∈ links H C := by
    rw [link_positions]
    exact mem_image_of_mem _ hp
  apply d.reserve hc he
  intro L sl lim pl _
  by_cases low : L.card ≤ c C
  · exact (d.sharp _ hc).2.1.capacity _ sl low
  obtain ⟨e,eq⟩ := card_eq_one.mp (show (L.erase p.1).card = 1 by
    rw [card_erase_of_mem pl]
    omega)
  have el : e ∈ L := mem_of_mem_erase (eq.symm ▸ mem_singleton_self _ : e ∈ L.erase p.1)
  obtain ⟨y,hy⟩ := (mem_filter.mp (sl el)).2
  obtain ⟨S,hs,hit⟩ := joint _ (mem_inter.mp hy).2
  refine ⟨S,hs,?_⟩
  intro r hr
  by_cases h : r = p.1
  · subst r
    exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hit (by simp)⟩⟩
  have re : r ∈ L.erase p.1 := mem_erase.mpr ⟨h,hr⟩
  rw [eq,mem_singleton] at re
  subst r
  exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,hit (by simp)⟩⟩

theorem single (hc : C ∈ comps K) (one : c C = 1) (high : 2 ≤ value unitCost C)
    (small : (incidences H C).card ≤ 5) : False := by
  have h := d.first.stage d.point
  have cs := (isClosedIn_of_mem_comps hc).1.trans d.sub
  have s := cs.trans (del_subset _ _)
  have r := d.cr.component d.edges hc
  have co := component_connected d.edges hc
  have ac := h.adm.mono cs
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have num := h.ih C cs r co Q hq
  have bud := d.rob.budget s hq
  have count : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  have nn : 0 ≤ excess (value unitCost C) (amount C Q) := by unfold excess;omega
  have ip := weak_intact unitCost (fun _ _ => le_rfl) co ac.edges_nonempty r
    (fun _ he => (ac.1.card3 _ he).le) ((nonnegative_iff hq).mpr nn)
    (fun A ha => h.ih A (ha.1.trans cs)) Q hq.1
  have no : ∀ a ∈ Q, score C a.1 a.2 = 1 := by
    intro a ha
    have pos := hq.2.1 a ha
    have le : score C a.1 a.2 ≤ 2 := Nat.sub_le _ _
    by_contra neg
    have full : score C a.1 a.2 = 2 := by omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (positions (H \ C) a.2).card from
      lt_of_lt_of_le (by decide) (d.rob.intact s (hq.1.1 a ha) full))
    exact d.one_off hc one (positions_subset _ (hq.1.1 a ha).support hp)
      (ip a ha full _ (mem_inter.mp (mem_sigma.mp hp).2).2)
  have low := num.1.resolve_right (by
    intro alt
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (incidences H C).card from
      Nat.zero_lt_of_lt (d.many hc))
    exact d.one_off hc one hp (alt.2.2 _ (point_mem hp)))
  have eq : amount C Q = Q.card := by
    unfold amount total
    rw [sum_congr rfl no,sum_const,smul_eq_mul,mul_one]
  unfold excess at low
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
  have := num.2 (by unfold excess;omega) a ha
  have := no a ha
  omega

end DegreeCut

theorem FirstQ.degree_four (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (hx : x ∈ verts H) : deg H x ≤ 4 := by
  by_contra! hd
  obtain ⟨K,c,d⟩ := h.five_cut z eq hx hd
  obtain ⟨C,hc,⟨one,high,small⟩|⟨two,high,small⟩⟩ := d.heavy
  · exact d.single hc one high small
  exact d.double hc two high small

theorem Terminal.outside_four (a : Terminal H G f l x y t) (h : FirstQ H)
    (z : Blank H) (eq : value unitCost H = 2) (ta : T ∈ A)
    (u : α) (hu : u ∈ verts (insert T G)) (out : u ∉ verts A) :
    deg (insert T G) u ≤ 4 := by
  have ut : u ∉ T := fun e => out (mem_verts_of_mem ta e)
  have gu : u ∈ verts G := by
    obtain ⟨e,he,ue⟩ := in_verts_iff.mp hu
    exact mem_verts_of_mem ((mem_insert.mp he).resolve_left (fun e => ut (e ▸ ue))) ue
  have same : (insert T G).filter (u ∈ ·) = G.filter (u ∈ ·) := by
    ext e
    simp only [mem_filter,mem_insert]
    grind
  have le := (E757.deg_mono a.sub.2.2 u).trans
    (h.degree_four z eq (verts_mono a.sub.2.2 gu))
  unfold deg
  rw [same]
  exact le

theorem FiveHost.has_column (h : FiveHost H (insert T G) A)
    (a : FiveFrame (insert T G) A g) (tr : Terminal H G f l x y t)
    (z : Blank H) (eq : value unitCost H = 2) (ta : T ∈ A) :
    ∃ l, CleanColumn (insert T G) A l := by
  obtain ⟨p,b,s⟩ := h.separate a
  exact h.column b s (tr.outside_four h.first z eq ta)
end JSP621.Score
