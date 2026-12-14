module
public import JSP621.OpenRows

/-! When all four triples are obstructed the degree bound at each terminal
is sharp. A pair of spokes in a single witness determines its opposite row. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {B I : System α} {U T e f h : Finset α}
  {W : α → System α} {x y t z c p q s : α}

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem spoke_table : ∀ S ∈ ({five,six} : Finset (System ℕ)), ∀ t ∈ S,
    (∀ i ∈ t, Overlap.valence S i ≤ 2) →
    ∀ e ∈ S.erase t, (e ∩ t).Nonempty →
    ∀ f ∈ S.erase t, (f ∩ t).Nonempty → e ≠ f →
    ∀ c ∈ e, c ∈ f → ∀ p ∈ e, p ≠ c → p ∉ t → ∀ q ∈ f, q ≠ c → q ∉ t →
    ∃ j ∈ S.erase t, p ∈ j ∧ q ∈ j ∧
      ∀ r ∈ j, r ≠ p → r ≠ q → ∃ k ∈ S.erase t, c ∈ k ∧ r ∈ k := by
  decide +kernel

private theorem Copy.spokes (a : Copy I) (ht : T ∈ I) (low : ∀ i ∈ T, deg I i ≤ 2)
    (he : e ∈ I) (et : e ≠ T) (ee : (e ∩ T).Nonempty)
    (hf : f ∈ I) (ft : f ≠ T) (ff : (f ∩ T).Nonempty) (ne : e ≠ f)
    (ce : c ∈ e) (cf : c ∈ f) (pe : p ∈ e) (pc : p ≠ c) (pt : p ∉ T)
    (qf : q ∈ f) (qc : q ≠ c) (qt : q ∉ T) :
    ∃ j ∈ I.erase T, p ∈ j ∧ q ∈ j ∧
      ∀ r ∈ j, r ≠ p → r ≠ q → ∃ k ∈ I.erase T, c ∈ k ∧ r ∈ k := by
  obtain ⟨S,hs,g,d⟩ := a
  rw [← d.eq] at ht he hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
  have hit : ∀ a ∈ S, (a.image g ∩ u.image g).Nonempty → (a ∩ u).Nonempty := by
    rintro a ha ⟨x,hx⟩
    obtain ⟨xa,xu⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xa
    obtain ⟨j,hj,eq⟩ := mem_image.mp xu
    exact ⟨i,mem_inter.mpr ⟨hi,d.inj (mem_verts_of_mem hu hj) (mem_verts_of_mem ha hi) eq ▸ hj⟩⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ce
  obtain ⟨b',hb',eq⟩ := mem_image.mp cf
  have bw : b ∈ w := d.inj (mem_verts_of_mem hw hb') (mem_verts_of_mem hv hb) eq ▸ hb'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp pe
  obtain ⟨l,hl,rfl⟩ := mem_image.mp qf
  obtain ⟨j,hj,ij,lj,each⟩ := spoke_table S hs u hu (fun i hi =>
    (d.degree (mem_verts_of_mem hu hi)).le.trans (low _ (mem_image_of_mem _ hi)))
    v (mem_erase.mpr ⟨fun h => et (h ▸ rfl),hv⟩) (hit _ hv ee)
    w (mem_erase.mpr ⟨fun h => ft (h ▸ rfl),hw⟩) (hit _ hw ff)
    (fun h => ne (h ▸ rfl)) b hb bw i hi (fun h => pc (congrArg g h))
    (fun h => pt (mem_image_of_mem _ h)) l hl (fun h => qc (congrArg g h))
    (fun h => qt (mem_image_of_mem _ h))
  have get : ∀ k ∈ S.erase u, k.image g ∈ I.erase (u.image g) := by
    intro k hk
    obtain ⟨ne,hk⟩ := mem_erase.mp hk
    exact mem_erase.mpr ⟨fun h => ne (d.edge_inj hk hu h),d.edge hk⟩
  refine ⟨_,get _ hj,mem_image_of_mem _ ij,mem_image_of_mem _ lj,?_⟩
  intro r hr rp rq
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
  obtain ⟨k,hk,bk,nk⟩ := each n hn (fun h => rp (congrArg g h)) (fun h => rq (congrArg g h))
  exact ⟨_,get _ hk,mem_image_of_mem _ bk,mem_image_of_mem _ nk⟩

structure Rows (B : System α) (U : Finset α) (W : α → System α) : Prop extends FourSet B U where
  rows : ∀ x ∈ U, OpenRow B U x (W x)

namespace Rows
variable (d : Rows B U W)
include d

private theorem exhaust (ht : t ∈ U) :
    (∀ e ∈ B, t ∈ e → ∃ z ∈ U, e ∈ W z) ∧ ∀ z ∈ U.erase t, deg (W z) t ≤ 1 := by
  let A := U.erase t
  let E := fun x => (W x).filter (t ∈ ·)
  have pos : ∀ x ∈ A, 1 ≤ (E x).card := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    obtain ⟨e,he,te⟩ := in_verts_iff.mp ((d.rows x hx).meets d.toFourSet (mem_erase.mpr ⟨ne.symm,ht⟩))
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,te⟩⟩
  have dis : (A : Set α).PairwiseDisjoint E := by
    intro x hx y hy ne
    exact ((d.rows _ (mem_of_mem_erase hx)).apart d.toFourSet
      (d.rows _ (mem_of_mem_erase hy)) ne).1.mono (filter_subset _ _) (filter_subset _ _)
  have sub : A.biUnion E ⊆ B.filter (t ∈ ·) := by
    intro e he
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp he
    exact mem_filter.mpr ⟨(d.rows _ (mem_of_mem_erase hx)).sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have n : A.card = 3 := by rw [show A = _ from rfl,card_erase_of_mem ht,d.size]
  have m := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one,n,← card_biUnion dis] at m
  have le : (B.filter (t ∈ ·)).card ≤ 3 := d.low _ ht
  have eq := eq_of_subset_of_card_le sub (le.trans m)
  constructor
  · intro e he te
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp (eq.symm ▸ (show e ∈ B.filter (t ∈ ·) from
      mem_filter.mpr ⟨he,te⟩) : e ∈ A.biUnion E)
    exact ⟨x,mem_of_mem_erase hx,(mem_filter.mp h).1⟩
  intro z hz
  have bnd := (card_le_card sub).trans le
  rw [card_biUnion dis,← add_sum_erase _ _ (show z ∈ A from hz)] at bnd
  have rest := sum_le_sum (s := A.erase z) (fun x hx => pos x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (show z ∈ A from hz),n] at rest
  change (E z).card ≤ 1
  omega

theorem locate (ht : t ∈ U) (he : e ∈ B) (te : t ∈ e) : ∃ z ∈ U, e ∈ W z :=
  (d.exhaust ht).1 e he te

theorem off (ht : t ∈ U) (he : e ∈ B) (te : t ∈ e) (se : s ∈ e) (ne : s ≠ t) : s ∉ U :=
  fun hs => ne (card_le_one.mp (d.linear _ he) _ (mem_inter.mpr ⟨se,hs⟩) _
    (mem_inter.mpr ⟨te,ht⟩))

theorem join (hz : z ∈ U) (he : e ∈ W z) (se : s ∈ e) (ns : s ∉ U)
    (ht : t ∈ U) (hf : f ∈ B) (tf : t ∈ f) (sf : s ∈ f) : f ∈ W z := by
  obtain ⟨y,hy,fy⟩ := d.locate ht hf tf
  by_contra no
  have ne : z ≠ y := fun eq => no (eq.symm ▸ fy)
  exact disjoint_left.mp ((d.rows _ hz).apart d.toFourSet (d.rows _ hy) ne).2
    (mem_sdiff.mpr ⟨mem_verts_of_mem he se,ns⟩) (mem_sdiff.mpr ⟨mem_verts_of_mem fy sf,ns⟩)

private theorem used (hz : z ∈ U) (he : e ∈ W z) (ht : t ∈ U) (te : t ∈ e) :
    t ∈ U.erase z := by
  rw [← ((d.rows _ hz).counts d.toFourSet).2]
  exact mem_inter.mpr ⟨mem_verts_of_mem he te,ht⟩

theorem unique (hz : z ∈ U) (he : e ∈ W z) (hf : f ∈ W z) (ht : t ∈ U)
    (te : t ∈ e) (tf : t ∈ f) : e = f := by
  have ne := (mem_erase.mp (d.used hz he ht te)).1
  have le := (d.exhaust ht).2 z (mem_erase.mpr ⟨ne.symm,hz⟩)
  exact card_le_one.mp (show ((W z).filter (t ∈ ·)).card ≤ 1 from le) _
    (mem_filter.mpr ⟨he,te⟩) _ (mem_filter.mpr ⟨hf,tf⟩)

theorem complete (hz : z ∈ U) (he : e ∈ W z) (hf : f ∈ W z) (ne : e ≠ f)
    (hx : x ∈ U) (xe : x ∈ e) (hy : y ∈ U) (yf : y ∈ f)
    (ce : c ∈ e) (cf : c ∈ f) (pe : p ∈ e) (qf : q ∈ f) (pc : p ≠ c)
    (qc : q ≠ c) (pq : p ≠ q) (po : p ∉ U) (qo : q ∉ U) (hb : h ∈ B)
    (ph : p ∈ h) (qh : q ∈ h) :
    h ∈ W z ∧ ∀ r ∈ h, r ≠ p → r ≠ q → ∃ k ∈ B, c ∈ k ∧ r ∈ k := by
  have a := d.rows _ hz
  have fresh := a.fresh d.toFourSet
  have low : ∀ i ∈ U.erase z, deg (insert (U.erase z) (W z)) i ≤ 2 := by
    intro i hi
    obtain ⟨ne,iu⟩ := mem_erase.mp hi
    have := (d.exhaust iu).2 z (mem_erase.mpr ⟨ne.symm,hz⟩)
    have eq := E757.deg_erase_add_one (mem_insert_self _ (W z)) hi
    rw [erase_insert fresh] at eq
    omega
  have get := a.copy.spokes (mem_insert_self _ _) low
    (mem_insert_of_mem he) (fun eq => fresh (eq ▸ he)) ⟨x,mem_inter.mpr ⟨xe,d.used hz he hx xe⟩⟩
    (mem_insert_of_mem hf) (fun eq => fresh (eq ▸ hf)) ⟨y,mem_inter.mpr ⟨yf,d.used hz hf hy yf⟩⟩
    ne ce cf pe pc (fun h => po (mem_of_mem_erase h)) qf qc (fun h => qo (mem_of_mem_erase h))
  rw [erase_insert fresh] at get
  obtain ⟨j,hj,pj,qj,each⟩ := get
  have eq : j = h := by
    by_contra diff
    exact pq (card_le_one.mp (d.cl.1.1.linear _ (a.sub hj) _ hb diff) _
      (mem_inter.mpr ⟨pj,ph⟩) _ (mem_inter.mpr ⟨qj,qh⟩))
  subst j
  refine ⟨hj,?_⟩
  intro r hr rp rq
  obtain ⟨k,hk,ck,rk⟩ := each r hr rp rq
  exact ⟨k,a.sub hk,ck,rk⟩

end Rows
end JSP621.Score
