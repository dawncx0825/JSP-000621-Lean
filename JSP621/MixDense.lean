module
public import JSP621.MixHard

/-! If adding a terminal triple is obstructed by the sparse count,
every obstructing family contains the entire base of each shield.
Consequently one internal edge suffices to restore sparsity. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K G J L : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {f j T : Finset α} {x y z t u v w : α}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
private theorem gap_table : ∀ k : Fin 3, ∀ X ∈ (base k).powerset,
    X ≠ base k → (∃ e ∈ X, e ⊆ interior) →
    X.card + 2 ≤ (X.biUnion id ∩ interior).card := by
  decide +kernel

theorem Valid.proper_gap (ha : Valid H H a) (sub : J ⊆ a.1)
    (proper : ¬ a.1 ⊆ J) (pure : ∃ e ∈ J, e ⊆ a.2) :
    J.card + 2 ≤ (verts J ∩ a.2).card := by
  obtain ⟨_,_,k,g,hg,hE,hI⟩ := ha
  rw [hE] at sub proper
  let X := (base k).filter (fun e => e.image g ∈ J)
  have hx : X ⊆ base k := filter_subset _ _
  have eq : X.image (Finset.image g) = J := by
    refine Subset.antisymm ?_ ?_
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hf).2
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (sub he)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,he⟩)
  have ne : X ≠ base k := fun h => proper (by rw [← eq,h]; exact Subset.refl _)
  obtain ⟨e,he,hs⟩ := pure
  rw [hI] at hs
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (sub he)
  have fs : f ⊆ interior := by
    intro i hi
    obtain ⟨j,hj,hji⟩ := mem_image.mp (hs (mem_image_of_mem _ hi))
    exact hg (mem_union_right _ hj) (label_mem hf hi) hji ▸ hj
  have h := gap_table k X (mem_powerset.mpr hx) ne ⟨f,mem_filter.mpr ⟨hf,he⟩,fs⟩
  have weak : J.card ≤ X.card := by rw [← eq];exact card_image_le
  have m : (X.biUnion id ∩ interior).image g ⊆ verts J ∩ a.2 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hi
    rw [hI]
    exact mem_inter.mpr ⟨mem_verts_of_mem (mem_filter.mp hb).2 (mem_image_of_mem _ hb'),
      mem_image_of_mem _ hi'⟩
  have := card_le_card m
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr (inter_subset_right.trans subset_union_right)))] at this
  omega

theorem Shield.tight (l : Shield K Q c z w) (cls : ClassQ K) (sub : J ⊆ K)
    (hz : z ∈ verts J) (hw : w ∈ verts J) (tight : (verts J).card ≤ J.card + 2) :
    c.1 ⊆ J ∧ ∀ j v, Defect K K c j v → j ∈ J := by
  obtain ⟨j,v,d⟩ := l.contact
  let U := J ∩ c.1
  let W := J \ c.1
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
  have pure := l.stop _ (sub he) hze
  have hec : e ∈ c.1 := by
    by_contra hn
    have all : e ⊆ {v} := fun x hx => mem_singleton.mpr
      (d.unique (mem_sdiff.mpr ⟨sub he,hn⟩) hx (pure hx)).2
    have := card_le_card all
    rw [card_singleton,cls.1.1.card3 _ (sub he)] at this
    omega
  have heu : e ∈ U := mem_inter.mpr ⟨he,hec⟩
  have card : W.card + U.card = J.card := card_sdiff_add_card_inter J c.1
  have outside : verts W ∩ c.2 ⊆ {v} := by
    intro x hx
    obtain ⟨hv,hc⟩ := mem_inter.mp hx
    obtain ⟨a,ha,hx⟩ := in_verts_iff.mp hv
    exact mem_singleton.mpr (d.unique (sdiff_subset_sdiff sub (Subset.refl _) ha) hx hc).2
  have floor : U.card + 1 ≤ (verts U ∩ c.2).card := by
    by_cases h : c.1 ⊆ U
    · have hsub : c.2 ⊆ verts U := by
        have vb := d.valid
        obtain ⟨_,_,k,g,_,hE,hI⟩ := vb
        rw [hE] at h
        rw [hI]
        exact interior_support h
      have hsize : U.card ≤ 6 := (card_le_card inter_subset_right).trans d.valid.six.le
      rw [inter_eq_right.mpr hsub,d.valid.seven]
      omega
    have := d.valid.proper_gap (J := U) inter_subset_right h ⟨e,heu,pure⟩
    omega
  have hw' : W.Nonempty := by
    by_contra! hn
    have sub' : J ⊆ c.1 := sdiff_eq_empty_iff_subset.mp hn
    have hsize : J.card ≤ 6 := (card_le_card sub').trans d.valid.six.le
    have hgap : J.card + 3 ≤ (verts J).card := by
      have ne : ¬ c.1 ⊆ J := by
        intro h
        have eq := Subset.antisymm sub' h
        have := d.valid.end_count
        have := d.valid.seven
        have := card_sdiff_add_card_inter (verts J) c.2
        have h' : c.2 ⊆ verts J := by
          obtain ⟨_,_,k,g,_,e,i⟩ := d.valid
          rw [i]
          rw [e] at h
          exact interior_support h
        rw [inter_eq_right.mpr h'] at this
        rw [eq] at tight this
        have := d.valid.six
        omega
      have hlow := d.valid.proper_gap sub' ne ⟨e,he,pure⟩
      have hlt := card_lt_card (show verts J ∩ c.2 ⊂ verts J from
        ⟨inter_subset_left,fun rev => l.outside (mem_inter.mp (rev hw)).2⟩)
      omega
    omega
  have ws : W ⊆ K := sdiff_subset.trans sub
  have cw := sparse_count (cls.1.mono ws) (sparse_subset cls.2.1 ws) hw'
  have vl : (verts U ∩ c.2) ∪ verts W ⊆ verts J :=
    union_subset (inter_subset_left.trans (verts_mono inter_subset_left)) (verts_mono sdiff_subset)
  have vc := card_le_card vl
  have vs := card_union_add_card_inter (verts U ∩ c.2) (verts W)
  have ov : (verts U ∩ c.2) ∩ verts W ⊆ verts W ∩ c.2 := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨h',(mem_inter.mp h).2⟩
  have := card_le_card (ov.trans outside)
  rw [card_singleton] at this
  constructor
  · by_contra no
    have low := d.valid.proper_gap (J := U) inter_subset_right (fun h => no
      (h.trans inter_subset_left)) ⟨e,heu,pure⟩
    omega
  intro i u di
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((verts U ∩ c.2) ∩ verts W).card by omega)
  obtain ⟨hv,hc⟩ := mem_inter.mp (ov hp)
  obtain ⟨a,ha,hpa⟩ := in_verts_iff.mp hv
  have eq := (di.unique (sdiff_subset_sdiff sub (Subset.refl _) ha) hpa hc).1
  exact eq ▸ (mem_sdiff.mp ha).1


theorem Shield.fix (l : Shield K Q c z w) (cls : ClassQ K) (hz : z ∈ T) (hw : w ∈ T)
    (sub : L ⊆ insert T K) (hL : InA L ∧ QFree L) {e : Finset α} (he : e ∈ c.1) :
    ClassQ (L.erase e) := by
  refine ⟨hL.1.mono (erase_subset _ _),?_,hL.2.mono (erase_subset _ _)⟩
  intro S hS
  let U := (L.erase e).filter (· ⊆ S)
  let J := U.erase T
  change U.card + 2 ≤ S.card
  have jsub : J ⊆ K := by
    intro f hf
    obtain ⟨n,hf⟩ := mem_erase.mp hf
    exact (mem_insert.mp (sub (mem_of_mem_erase (mem_filter.mp hf).1))).resolve_left n
  have vs : verts J ⊆ S := by
    intro x hx
    obtain ⟨f,hf,hxf⟩ := in_verts_iff.mp hx
    exact (mem_filter.mp (mem_of_mem_erase hf)).2 hxf
  have bound := cls.2.1 S hS
  have le : J.card + 2 ≤ S.card := le_trans (Nat.add_le_add_right
    (card_le_card (show J ⊆ K.filter (· ⊆ S) from fun _ hf =>
      mem_filter.mpr ⟨jsub hf,(mem_filter.mp (mem_of_mem_erase hf)).2⟩)) _) bound
  by_cases ht : T ∈ U
  · have eq : J.card + 1 = U.card := card_erase_add_one ht
    have ts := (mem_filter.mp ht).2
    by_contra! hbad
    have n : J.Nonempty := by
      by_contra! h
      have h0 := card_eq_zero.mpr h
      have hc := card_le_card ts
      rw [hL.1.1.card3 _ (mem_of_mem_erase (mem_filter.mp ht).1)] at hc
      omega
    have low := sparse_count (cls.1.mono jsub) (sparse_subset cls.2.1 jsub) n
    have hi := card_le_card vs
    have same := eq_of_subset_of_card_le vs (by omega)
    have contain : T ⊆ verts J := by rw [same];exact ts
    have em := (l.tight cls jsub (contain hz) (contain hw) (by omega)).1 he
    exact (mem_erase.mp (mem_filter.mp (mem_of_mem_erase em)).1).1 rfl
  rwa [show J = U from erase_eq_of_notMem ht] at le

end JSP621.Score
