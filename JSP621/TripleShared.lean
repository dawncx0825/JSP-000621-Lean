module
public import JSP621.TripleCore

/-! Eliminate three-way coincidence, and restrict every two-way
coincidence to two hard prescriptions with an independent third arm
or a ready third prescription when an end is externally supplied. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {P : Finset (Occ α)}
  {a b c : Occ α} {x y z u v w p : α} {f j : Finset α}

theorem Defect.not_easy (d : Defect H H a f u) (bad : ¬ Ready H a x) :
    ¬ Easy a u x := by
  rintro ⟨U,hU,hxU,hu,hh⟩
  apply bad
  refine ⟨U,hU,hxU,?_⟩
  intro e he hd
  by_cases h : e ∈ a.1
  · exact hh e h
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hd
  rw [(d.unique (mem_sdiff.mpr ⟨he,h⟩) hp hp').1]
  exact ⟨u,mem_inter.mpr ⟨d.hit,hu⟩⟩

namespace FailedThree
variable (s : FailedThree H P a b c x y z)
include s

theorem no_two_demands (A : Defect H H a f u) (B : Defect H H b j v)
    (na : ¬ Ready H a x) (nb : ¬ Ready H b y)
    {T : Finset α} (ht : IsTauSet H T) (hz : z ∈ T)
    (pa : ∃ p ∈ T, Demand a f u x p) (pb : ∃ p ∈ T \ a.2, Demand b j v y p) : False := by
  obtain ⟨p,hp,hpa⟩ := pa
  obtain ⟨q,hq,hqb⟩ := pb
  obtain ⟨U,hU,hx,sub⟩ := A.adjust s.st.cr s.st.ha.edges_nonempty s.atA
    (A.not_easy na) ht hp hpa
  obtain ⟨V,hV,hy,sub'⟩ := B.adjust s.st.cr s.st.ha.edges_nonempty s.atB
    (B.not_easy nb) hU (sub hq) hqb
  apply s.bad
  have xV := sub' (mem_sdiff.mpr ⟨hx,disjoint_left.mp (s.st.hp.1.2 s.ha s.hb s.ab) s.atA⟩)
  have zU := sub (mem_sdiff.mpr ⟨hz,disjoint_right.mp (s.st.hp.1.2 s.ha s.hc s.ac) s.atC⟩)
  have zV := sub' (mem_sdiff.mpr ⟨zU,disjoint_right.mp (s.st.hp.1.2 s.hb s.hc s.bc) s.atC⟩)
  exact ⟨_,hV,insert_subset xV (insert_subset hy (singleton_subset_iff.mpr zV))⟩

theorem shared_hard (A : Defect H H a f u) (B : Defect H H b f v) :
    ¬ Ready H a x := by
  rintro ⟨U,hU,hx,ta⟩
  obtain ⟨V,hV,hy,tb⟩ := B.valid.single s.atB
  have vc := s.st.hp.1.1 _ s.hc
  obtain ⟨W,hW,hz,tc⟩ := vc.single s.atC
  let G := (stripped H a b c).erase f
  obtain ⟨L,hl,tl,cl⟩ := reduce_critical (H := G)
    (s.st.ha.mono (erase_subset _ _ |>.trans sdiff_subset)).edges_nonempty
  have hs : L ⊆ stripped H a b c := hl.trans (erase_subset _ _)
  have lt : tau L + 8 < tau H := by
    by_contra! h
    have h2 := (s.stripped_limit hs cl).2 h
    have sub : middle a b c ∩ verts L ⊆ c.2 ∩ verts L := by
      intro p hp
      obtain ⟨hm,hv⟩ := mem_inter.mp hp
      obtain ⟨e,he,hpe⟩ := in_verts_iff.mp hv
      obtain ⟨he,n⟩ := mem_sdiff.mp (hs he)
      have ne := (mem_erase.mp (hl (show e ∈ L from by assumption))).1
      refine mem_inter.mpr ⟨?_,hv⟩
      rcases mem_union.mp hm with h|h
      · exact (ne (A.unique (mem_sdiff.mpr ⟨he,fun t => n (mem_union_left _ t)⟩) hpe h).1).elim
      rcases mem_union.mp h with h|h
      · exact (ne (B.unique (mem_sdiff.mpr ⟨he,fun t => n (mem_union_right _
          (mem_union_left _ t))⟩) hpe h).1).elim
      exact h
    have valid : L ⊆ H \ c.1 := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hs he)).1,fun he' =>
        (mem_sdiff.mp (hs he)).2 (mem_union_right _ (mem_union_right _ he'))⟩
    have := (card_le_card sub).trans (vc.leaf_contact (s.st.hp.2.1 _ s.hc) valid).1
    omega
  obtain ⟨T,hT,_⟩ := exists_tauSet (E := G)
    (s.st.ha.mono (erase_subset _ _ |>.trans sdiff_subset)).edges_nonempty
  have hit : IsTransversal H (U ∪ (V ∪ (W ∪ T))) := by
    intro e he
    by_cases hd : Disjoint e a.2
    · have ef : e ≠ f := fun eq => disjoint_left.mp hd (eq.symm ▸ A.hit) A.inside
      have ha : e ∉ a.1 := fun h => by
        have := A.valid.two_inside h
        rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at this
        omega
      by_cases hb : e ∈ b.1
      · exact isTransversal_mono (subset_union_left.trans subset_union_right) tb e hb
      by_cases hc : e ∈ c.1
      · exact isTransversal_mono (subset_union_left.trans
          (subset_union_right.trans subset_union_right)) tc e hc
      exact isTransversal_mono (subset_union_right.trans
        (subset_union_right.trans subset_union_right)) hT.1 e
        (mem_erase.mpr ⟨ef,mem_sdiff.mpr ⟨he,by simp [ha,hb,hc]⟩⟩)
    obtain ⟨t,ht⟩ := ta e he hd
    exact ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_union_left _ (mem_inter.mp ht).2⟩⟩
  apply s.bad
  refine ⟨_,⟨hit,le_antisymm ?_ (tau_le_card hit)⟩,insert_subset (mem_union_left _ hx)
    (insert_subset (mem_union_right _ (mem_union_left _ hy)) (singleton_subset_iff.mpr
      (mem_union_right _ (mem_union_right _ (mem_union_left _ hz)))))⟩
  have := card_union_le U (V ∪ (W ∪ T))
  have := card_union_le V (W ∪ T)
  have := card_union_le W T
  have := hT.2
  omega

theorem common (A : Defect H H a f u) (B : Defect H H b f v)
    (C : Defect H H c f w) : False := by
  obtain ⟨T,ht,hz,sub⟩ := C.through_contact s.st.cr s.st.ha.edges_nonempty s.atC
  have hw := sub (mem_insert_self _ _)
  have na := disjoint_right.mp (s.st.hp.1.2 s.ha s.hc s.ac) C.inside
  have nb := disjoint_right.mp (s.st.hp.1.2 s.hb s.hc s.bc) C.inside
  exact s.no_two_demands A B (s.shared_hard A B) (s.flip.shared_hard B A) ht hz
    ⟨w,hw,na,Or.inl C.hit⟩ ⟨w,mem_sdiff.mpr ⟨hw,na⟩,nb,Or.inl C.hit⟩

theorem shared_isolates (A : Defect H H a f u) (B : Defect H H b f v)
    (C : Defect H H c j w) (nc : ¬ Ready H c z)
    (hp : p ∈ insert u (verts a.1 \ a.2)) (dem : Demand c j w z p) : False := by
  obtain ⟨T,ht,hx,sub⟩ := A.through_contact s.st.cr s.st.ha.edges_nonempty s.atA
  have hu := sub (mem_insert_self _ _)
  have nb := disjoint_left.mp (s.st.hp.1.2 s.ha s.hb s.ab) A.inside
  have hn := disjoint_left.mp (s.st.hp.1.2 s.ha s.hc s.ac) A.inside
  exact s.rotate.flip.no_two_demands C B nc (s.flip.shared_hard B A) ht hx
    ⟨p,sub hp,dem⟩ ⟨u,mem_sdiff.mpr ⟨hu,hn⟩,nb,Or.inl A.hit⟩


end FailedThree
end JSP621.Score
