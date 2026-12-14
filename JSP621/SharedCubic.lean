module
public import JSP621.SharedSpokes

/-! Cubicity of the opposite row. Its two private links leave
at most one slot outside the main component. The resulting
total upper bound is 23, against 24 required by deletion. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H G A D K S : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "U" => ({g 6,g 0,g 1} : Finset α)
local notation "V" => ({g 6,g 2,g 3} : Finset α)
local notation "W" => ({g 6,g 4,g 5} : Finset α)
local notation "R" => ({g 1,g 3,g 5} : Finset α)
variable (d : SharedRow H G A D T g)
  (hub : deg (insert T G) (g 6) = 3) (k : SharedCost (insert T G) K S T (g 1) c)
include d hub k

private theorem private_link (eq : K = del N {g 1}) :
    ∀ e ∈ ({U,R} : System α), e ∈ N \ K ∧ e ⊆ insert (g 1) (verts S) := by
  have hs := (d.spoke_center hub k).1
  obtain ⟨u,v,w,r⟩ := d.spokes
  have kv : V ∈ K := by
    rw [eq]
    refine mem_del_of_not_mem (d.sub v) ?_
    simp [d.dif (by decide : 1 ∈ seven) (by decide : 6 ∈ seven) (by decide),
      d.dif (by decide : 1 ∈ seven) (by decide : 2 ∈ seven) (by decide),
      d.dif (by decide : 1 ∈ seven) (by decide : 3 ∈ seven) (by decide)]
  have kw : W ∈ K := by
    rw [eq]
    refine mem_del_of_not_mem (d.sub w) ?_
    simp [d.dif (by decide : 1 ∈ seven) (by decide : 6 ∈ seven) (by decide),
      d.dif (by decide : 1 ∈ seven) (by decide : 4 ∈ seven) (by decide),
      d.dif (by decide : 1 ∈ seven) (by decide : 5 ∈ seven) (by decide)]
  have cl := (isClosedIn_of_mem_comps k.special).2
  have vs := cl V kv (not_disjoint_iff.mpr ⟨g 6,by simp,hs⟩)
  have ws := cl W kw (not_disjoint_iff.mpr ⟨g 6,by simp,hs⟩)
  intro e he
  rw [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact ⟨mem_sdiff.mpr ⟨d.sub u,(d.missed k).1⟩,
      insert_subset (mem_insert_of_mem hs)
        (insert_subset (mem_insert_of_mem (mem_verts_of_mem k.ts (d.on (by decide))))
          (singleton_subset_iff.mpr (mem_insert_self _ _)))⟩
  exact ⟨mem_sdiff.mpr ⟨d.sub r,(d.missed k).2⟩,
    insert_subset (mem_insert_self _ _)
      (insert_subset (mem_insert_of_mem (mem_verts_of_mem vs (by simp)))
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_verts_of_mem ws (by simp)))))⟩

private theorem private_slots (eq : K = del N {g 1}) (r : (N \ K).card = 4) :
    ∑ C ∈ (comps K).erase S, c C ≤ 1 := by
  let L := (comps K).erase S
  have kn : ∀ e ∈ K, e.Nonempty := fun e he => d.hn _ (del_subset _ _ (k.sub he))
  have hv := mem_verts_of_deg_pos (show 0 < deg N (g 1) from by have := k.degree;omega)
  have sub := lt_of_le_of_lt k.sub (del_strict hv)
  have pr := d.private_link hub k eq
  rcases L.eq_empty_or_nonempty with empty|many
  · change ∑ C ∈ L, c C ≤ 1
    rw [empty,sum_empty];decide
  have strict := strict_matching d.tr.co d.hn d.tr.crit L c many
    (fun C hC => ⟨nonempty_of_mem_comps (mem_of_mem_erase hC),lt_of_le_of_lt
      (isClosedIn_of_mem_comps (mem_of_mem_erase hC)).1 sub⟩)
    (fun _ hu _ hw ne => disjoint_verts_of_comps (mem_of_mem_erase hu) (mem_of_mem_erase hw) ne)
    (fun _ hC => (k.slot _ (mem_of_mem_erase hC)).capacity)
  have lim : L.biUnion (links N) ⊆ (N \ K) \ {U,R} := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨ne,hc⟩ := mem_erase.mp hc
    refine mem_sdiff.mpr ⟨surviving_links N K (mem_biUnion.mpr ⟨C,hc,ec⟩),?_⟩
    intro ep
    obtain ⟨x,hx⟩ := (mem_filter.mp ec).2
    obtain ⟨xe,xc⟩ := mem_inter.mp hx
    have xk := verts_mono (isClosedIn_of_mem_comps hc).1 xc
    rw [k.support] at xk
    exact disjoint_left.mp (disjoint_verts_of_comps hc k.special ne) xc
      ((mem_insert.mp ((pr e ep).2 xe)).resolve_left (mem_erase.mp xk).1)
  have bound := strict.trans_le (card_le_card lim)
  have sz := card_sdiff_add_card_eq_card (show ({U,R} : System α) ⊆ N \ K from
    fun _ h => (pr _ h).1)
  rw [card_pair d.spoke_ne.2.2.2.1,r] at sz
  change ∑ C ∈ L, c C ≤ 1
  exact Nat.le_of_lt_succ (bound.trans_le (by omega))

private theorem exclude : False := by
  have hv := mem_verts_of_deg_pos (show 0 < deg N (g 1) by have := k.degree;omega)
  have sub := lt_of_le_of_lt k.sub (del_strict hv)
  have sn := (isClosedIn_of_mem_comps k.special).1.trans sub.1
  obtain ⟨⟨Q,q,le,pos,tie⟩,one⟩ :=
    k.base.resolve_right fun bad => d.no_copy hub k bad.1.2.1
  obtain ⟨F,fs,n,free,hit⟩ := d.shield hub k q
  have bound := shared_protect d.rob sn q pos le tie fs n free hit
  have dv := k.degree
  have card := card_sdiff_add_card_eq_card sub.1
  have de := card_eq_card_del_add_deg N (g 1)
  have size := card_le_card k.sub
  have slack := k.slack
  have r : (N \ K).card = 4 := by omega
  have eq : K = del N {g 1} := eq_of_subset_of_card_le k.sub (by omega)
  have cap := d.private_slots hub k eq r
  have add := add_sum_erase (comps K) c k.special
  have ss := k.special
  have total := (d.aggregate sub k.slot (fun C => if C = S then 1 else 0) (by
    intro C hC
    split
    next e => subst C;omega
    next e => rw [add_zero];exact (k.ordinary C (mem_erase.mpr ⟨e,hC⟩)).2.2.1)).2
  rw [sum_ite_eq',ite_eq_left ss] at total
  have lost := triple_lost_budget d.tr.linear.card3 sub.1
  have pt := (removed_subset (singleton_subset_iff.mpr hv)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono k.sub))
  have dl := sum_le_sum_of_subset (f := deg N) pt
  rw [sum_singleton] at dl
  have := k.lower
  omega

omit k in
private theorem first_cubic (sm : SharedInd N T) : deg N (g 1) = 3 := by
  have low : 3 ≤ deg N (g 1) := d.high (d.on (by decide : 0 ∈ ({0,2,4} : Finset ℕ)))
    (d.sub d.spokes.1) (by simp) (by simp)
  by_contra ne
  obtain ⟨K,S,c,k⟩ := d.reduce sm d.spoke_row (by omega)
  exact d.exclude hub k

omit hub k in
theorem even_rotate {i : ℕ} (hi : i ∈ ({0,2,4} : Finset ℕ)) :
    SharedRow H G A D T (g ∘ rotate i) := by
  have sub : ({0,2,4} : Finset ℕ) ⊆ rim := by decide
  refine ⟨d.first,d.tr,d.rob,(rotation (sub hi)).comp d.label,d.sub,?_,d.sd,d.other,d.ed,d.vd,d.degrees⟩
  have tab : ∀ i ∈ ({0,2,4} : Finset ℕ), ({0,2,4} : Finset ℕ).image (rotate i) =
      {0,2,4} := by decide
  have eq := congrArg (image g) (tab i hi)
  rw [image_image] at eq
  rw [d.row]
  simpa only [image_insert,image_singleton] using eq.symm

omit hub k in
theorem p_cubic (sm : SharedInd N T) (hub : deg N (g 6) = 3)
    (i : ℕ) (hi : i ∈ ({1,3,5} : Finset ℕ)) : deg N (g i) = 3 := by
  have tab : ∀ i ∈ ({1,3,5} : Finset ℕ), ∃ k ∈ ({0,2,4} : Finset ℕ),
      rotate k 1 = i ∧ rotate k 6 = 6 := by decide
  obtain ⟨j,hj,e,f⟩ := tab i hi
  have := (d.even_rotate hj).first_cubic (by simpa only [Function.comp_apply,f] using hub) sm
  simpa only [Function.comp_apply,e] using this

end JSP621.Score.SharedRow
