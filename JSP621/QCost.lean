module
public import JSP621.QFold
public import JSP621.ExteriorLower

/-! Counts and transversal comparison for a parity fold. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H K : System α} {g : ℕ → α}
  {W : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)
variable (d : QFold N A g W z)
include d

theorem ne : ∀ e ∈ M, e.Nonempty :=
  fun _ he => card_pos.mp (by rw [d.triple he]; decide)

theorem rim_size : (U).card = 6 := by
  rw [card_image_of_injOn (d.inj.mono (show ↑Obstruction.rim ⊆ (↑eight : Set ℕ) from
    fun _ h => (show Obstruction.rim ⊆ eight by decide) h))]
  decide

theorem ext_size : (R).card + 6 = N.card ∧ (verts R).card + 2 = (verts N).card := by
  have ev : verts R ∩ V = U := by
    ext x
    rw [mem_inter]
    constructor
    · rintro ⟨h,v⟩
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp h
      exact d.arm_point v he xe
    intro h
    refine ⟨?_,d.rim_sub h⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨e,⟨he,xe⟩,_⟩ := d.arm hi
    exact mem_verts_of_mem he xe
  have vn := card_union_add_card_inter (verts R) V
  rw [← verts_union,sdiff_union_of_subset d.sub,ev,d.rim_size,d.cardV] at vn
  exact ⟨d.cardA ▸ card_sdiff_add_card_eq_card d.sub,by omega⟩

theorem folded_size : (M).card + 6 = N.card ∧ (verts M).card + 4 ≤ (verts N).card := by
  have sb : verts M ⊆ (verts N \ V) ∪ insert z (U \ W) := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    by_cases xv : x ∈ V
    · exact mem_union_right _ (mem_insert.mpr (d.support he xe xv))
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    have xr := mem_sdiff.mp (d.outside r ▸ (mem_sdiff.mpr ⟨xe,xv⟩ : x ∈ r.image p \ V))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_verts_of_mem (mem_sdiff.mp hr).1 xr.1,xv⟩)
  have le := (card_le_card sb).trans (card_union_le _ _)
  have := card_insert_le z (U \ W)
  have := card_sdiff_add_card_eq_card (verts_mono d.sub)
  have := card_sdiff_add_card_eq_card d.rim
  have := d.three
  have := d.rim_size
  have := d.cardV
  exact ⟨by rw [foldQ,card_image_of_injOn d.map_inj];exact d.ext_size.1, by omega⟩

theorem cost : tau N ≤ tau M + 2 := by
  obtain ⟨S,hs,_⟩ := exists_tauSet d.ne
  by_cases hit : z ∈ S
  · have tr : IsTransversal N (S.erase z ∪ W) := by
      intro e he
      by_cases ha : e ∈ A
      · obtain ⟨x,hx⟩ := d.cover e ha
        exact ⟨x,inter_subset_inter (Subset.refl _) subset_union_right hx⟩
      obtain ⟨y,hy⟩ := hs.1 (e.image p) (mem_image_of_mem _ (mem_sdiff.mpr ⟨he,ha⟩))
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
      refine ⟨x,mem_inter.mpr ⟨hx,?_⟩⟩
      by_cases xw : x ∈ W
      · exact mem_union_right _ xw
      exact mem_union_left _ (mem_erase.mpr ⟨fun eq => xw (eq.symm ▸ d.zw),
        by simpa [pinch,xw] using (mem_inter.mp hy).2⟩)
    have := (tau_le_card tr).trans (card_union_le _ _)
    have := card_erase_add_one hit
    have := d.three
    have := hs.2
    omega
  have tr : IsTransversal N (S ∪ ({6,7} : Finset ℕ).image g) := by
    intro e he
    by_cases ha : e ∈ A
    · rw [← d.label.eq] at ha
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx⟩ := six_noncritical.1 r hr
      exact ⟨g x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
        mem_union_right _ (mem_image_of_mem _ (mem_inter.mp hx).2)⟩⟩
    obtain ⟨y,hy⟩ := hs.1 (e.image p) (mem_image_of_mem _ (mem_sdiff.mpr ⟨he,ha⟩))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    have hy := (mem_inter.mp hy).2
    by_cases xw : x ∈ W
    · exact (hit (by simpa [pinch,xw] using hy)).elim
    exact ⟨x,mem_inter.mpr ⟨hx,mem_union_left _ (by simpa [pinch,xw] using hy)⟩⟩
  exact ((tau_le_card tr).trans (card_union_le _ _)).trans
    (Nat.add_le_add hs.2.le (card_image_le.trans (by decide)))

theorem value_lower (val : value unitCost N = 3) (s : K ⊆ M) (eq : tau K = tau M) :
    5 + 2 * ((M \ K).card : ℤ) ≤ value unitCost K := by
  obtain ⟨a,b⟩ := d.folded_size
  have := d.cost
  have := card_le_card (verts_mono s)
  have := card_sdiff_add_card_eq_card s
  rw [ordinary_value] at val ⊢
  omega

theorem strict : R ⊂ N :=
  ⟨sdiff_subset, fun h => by
    have := card_le_card h
    have := d.ext_size.1
    omega⟩

theorem ext_value (h : FirstQ H) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H) (sr : ClassQ R)
    (val : value unitCost N = 3) :
    value unitCost R = 1 ∧ tau R + 2 = tau N := by
  have lin := d.lin
  have r := d.strict
  have nr : N \ R = A := by
    ext e
    have : e ∈ A → e ∈ N := fun he => d.sub he
    simp only [mem_sdiff]
    tauto
  have lk : (links N R).card ≤ 6 := (card_le_card (filter_subset _ _)).trans
    (by rw [nr,d.cardA])
  have pos : (incidences N R).card ≤ 18 := by
    rw [incidences,nr,positions,card_sigma]
    have sm : ∑ e ∈ A, (e ∩ verts R).card ≤ ∑ _e ∈ A, 3 :=
      sum_le_sum (fun _ he => (card_le_card inter_subset_left).trans
        (lin.card3 _ (d.sub he)).le)
    simpa [d.cardA] using sm
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [lin.card3 _ he];decide)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical sr.1.edges_nonempty
  have kn := (sr.1.mono hk).edges_nonempty
  have v := Subset.refl (verts R)
  have gain : value unitCost R + 2 * (R \ K).card ≤ value unitCost K := by
    have := card_le_card ((verts_mono hk).trans v)
    have := card_sdiff_add_card_eq_card hk
    rw [ordinary_value,ordinary_value]
    omega
  choose! c hc using fun C (hc : C ∈ comps K) =>
    exterior_charge h lin cr co rob sn (sr.sub ((isClosedIn_of_mem_comps hc).1.trans hk))
      (lt_of_le_of_lt ((isClosedIn_of_mem_comps hc).1.trans hk) r)
      (ck.component kn hc) (component_connected kn hc)
  have cap : ∑ C ∈ comps K, c C < 6 + (R \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|ne
    · rw [he,sum_empty]
      omega
    have strict := strict_matching co hn cr _ c ne
      (fun C hm => ⟨nonempty_of_mem_comps hm,lt_of_le_of_lt
        ((isClosedIn_of_mem_comps hm).1.trans hk) r⟩)
      (fun _ hu _ hv => disjoint_verts_of_comps hu hv)
      (fun _ hm => (hc _ hm).2.1.capacity)
    exact (strict.trans_le (links_bound N K)).trans_le
      (((card_le_card (exterior_links hk)).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right lk _))
  have sm := sum_le_sum (s := comps K) (fun _ hm => (hc _ hm).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at sm
  have hi := positions_bound N K
  have hp := exterior_pos lin r.1 hk
  have up : value unitCost R < 10 := by omega
  have le : tau M ≤ tau R := by
    obtain ⟨S,hs,_⟩ := exists_tauSet sr.1.edges_nonempty
    have hit : IsTransversal M (S.image p) := by
      intro e he
      obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      obtain ⟨x,hx⟩ := hs.1 r hr
      exact ⟨p x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
        mem_image_of_mem _ (mem_inter.mp hx).2⟩⟩
    exact (tau_le_card hit).trans (card_image_le.trans hs.2.le)
  obtain ⟨a,b⟩ := d.ext_size
  have := d.cost
  rw [ordinary_value] at val up ⊢
  omega

end QFold
end JSP621.Score
