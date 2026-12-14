module
public import JSP621.BundleLeaf

/-! Keep all extra edges after removing the eighteen base edges.
Failure forces an exact rise of one over the exterior. Every critical
reduction that preserves this rise keeps at least two contact points. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K L : System α} {P : Finset (Occ α)}
  {a b c : Occ α} {x y z : α}

def middle (a b c : Occ α) := a.2 ∪ (b.2 ∪ c.2)
def stripped (H : System α) (a b c : Occ α) := H \ (a.1 ∪ (b.1 ∪ c.1))

theorem Valid.leaf_contact (_ha : Valid H H a) (pos : 0 < score H a.1 a.2)
    (hk : K ⊆ H \ a.1) :
    (a.2 ∩ verts K).card ≤ 1 ∧ ∀ p ∈ a.2, deg K p ≤ 1 := by
  have lim : (positions (H \ a.1) a.2).card ≤ 1 := by unfold score at pos; omega
  constructor
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hpv⟩ := mem_inter.mp hp
    obtain ⟨hq,hqv⟩ := mem_inter.mp hq
    obtain ⟨e,he,hpe⟩ := in_verts_iff.mp hpv
    obtain ⟨f,hf,hqf⟩ := in_verts_iff.mp hqv
    have he' : (⟨e,p⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
      mem_sigma.mpr ⟨hk he,mem_inter.mpr ⟨hpe,hp⟩⟩
    have hf' : (⟨f,q⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
      mem_sigma.mpr ⟨hk hf,mem_inter.mpr ⟨hqf,hq⟩⟩
    exact congrArg (fun i : Position α => i.2) (card_le_one.mp lim _ he' _ hf')
  intro p hp
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,hpe⟩ := mem_filter.mp he
  obtain ⟨hf,hpf⟩ := mem_filter.mp hf
  have he' : (⟨e,p⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
    mem_sigma.mpr ⟨hk he,mem_inter.mpr ⟨hpe,hp⟩⟩
  have hf' : (⟨f,p⟩ : Position α) ∈ positions (H \ a.1) a.2 :=
    mem_sigma.mpr ⟨hk hf,mem_inter.mpr ⟨hpf,hp⟩⟩
  exact congrArg Sigma.fst (card_le_one.mp lim _ he' _ hf')

namespace FailedThree
variable (s : FailedThree H P a b c x y z)
include s

theorem packing : ({a,b,c} : Finset (Occ α)) ⊆ P ∧ ({a,b,c} : Finset (Occ α)).card = 3 :=
  ⟨insert_subset s.ha (insert_subset s.hb (singleton_subset_iff.mpr s.hc)),
   by rw [card_insert_of_notMem (by simp [s.ab,s.ac]),card_pair s.bc]⟩

theorem drop : tau H = tau (del H (middle a b c)) + 9 := by
  have := s.st.bundle_drop s.packing.1 (by rw [s.eq];decide) (by rw [s.packing.2];decide)
  rwa [s.packing.2,biUnion_insert,biUnion_insert,singleton_biUnion] at this

theorem raw_lower : tau H ≤ tau (stripped H a b c) + 8 := by
  obtain ⟨T,hT,_⟩ := exists_tauSet (E := stripped H a b c)
    (s.st.ha.mono sdiff_subset).edges_nonempty
  obtain ⟨A,hA,hx,ta⟩ := (s.st.hp.1.1 _ s.ha).single s.atA
  obtain ⟨B,hB,hy,tb⟩ := (s.st.hp.1.1 _ s.hb).single s.atB
  obtain ⟨C,hC,hz,tc⟩ := (s.st.hp.1.1 _ s.hc).single s.atC
  have hit : IsTransversal H (A ∪ (B ∪ (C ∪ T))) := by
    intro e he
    by_cases ha : e ∈ a.1
    · exact isTransversal_mono subset_union_left ta e ha
    by_cases hb : e ∈ b.1
    · exact isTransversal_mono (subset_union_left.trans subset_union_right) tb e hb
    by_cases hc : e ∈ c.1
    · exact isTransversal_mono (subset_union_left.trans
        (subset_union_right.trans subset_union_right)) tc e hc
    exact isTransversal_mono (subset_union_right.trans
      (subset_union_right.trans subset_union_right)) hT.1 e
      (mem_sdiff.mpr ⟨he,by simp [ha,hb,hc]⟩)
  by_contra! no
  apply s.bad
  refine ⟨_,⟨hit,le_antisymm ?_ (tau_le_card hit)⟩,insert_subset (mem_union_left _ hx)
    (insert_subset (mem_union_right _ (mem_union_left _ hy)) (singleton_subset_iff.mpr
      (mem_union_right _ (mem_union_right _ (mem_union_left _ hz)))))⟩
  have := card_union_le A (B ∪ (C ∪ T))
  have := card_union_le B (C ∪ T)
  have := card_union_le C T
  have := hT.2
  omega

theorem strip_leaf (hk : K ⊆ stripped H a b c) :
    (middle a b c ∩ verts K).card ≤ 3 ∧ ∀ z ∈ middle a b c, deg K z ≤ 1 := by
  have mem : ∀ d ∈ ({a,b,c} : Finset (Occ α)), K ⊆ H \ d.1 := by
    intro d hd e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp (hk he)
    exact mem_sdiff.mpr ⟨he,fun hm => hn (by
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> simp [hm])⟩
  have A := (s.st.hp.1.1 _ s.ha).leaf_contact (s.st.hp.2.1 _ s.ha) (mem a (by simp))
  have B := (s.st.hp.1.1 _ s.hb).leaf_contact (s.st.hp.2.1 _ s.hb) (mem b (by simp))
  have C := (s.st.hp.1.1 _ s.hc).leaf_contact (s.st.hp.2.1 _ s.hc) (mem c (by simp))
  constructor
  · rw [middle,union_inter_distrib_right,union_inter_distrib_right]
    have := card_union_le (a.2 ∩ verts K) (b.2 ∩ verts K ∪ c.2 ∩ verts K)
    have := card_union_le (b.2 ∩ verts K) (c.2 ∩ verts K)
    omega
  intro p hp
  exact (mem_union.mp hp).elim (A.2 p) fun hm => (mem_union.mp hm).elim (B.2 p) (C.2 p)

theorem stripped_limit (hk : K ⊆ stripped H a b c) (ck : Critical K) :
    tau K + 8 ≤ tau H ∧ (tau H ≤ tau K + 8 → 2 ≤ (middle a b c ∩ verts K).card) := by
  let R : Finset (Occ α) := {a,b,c}
  have hv : R.biUnion Prod.snd = middle a b c := by
    rw [show R = {a,b,c} by rfl,biUnion_insert,biUnion_insert,singleton_biUnion];rfl
  have dis : Disjoint (R.biUnion Prod.fst) K := by
    rw [show R = {a,b,c} by rfl,biUnion_insert,biUnion_insert,singleton_biUnion]
    exact disjoint_left.mpr fun e he h => (mem_sdiff.mp (hk h)).2 he
  have strict : K ⊂ H := by
    refine ⟨hk.trans sdiff_subset,fun h => ?_⟩
    have va := s.st.hp.1.1 _ s.ha
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < a.1.card by rw [va.six];decide)
    exact (mem_sdiff.mp (hk (h (va.2.1 he)))).2 (mem_union_left _ he)
  have hh := s.st.bundle_leaf s.packing.1 (insert_nonempty _ _) strict ck
    (by rw [hv]; exact (s.strip_leaf hk).2) dis
  rw [s.eq,s.packing.2,hv] at hh
  have := (s.strip_leaf hk).1
  omega

theorem stripped_tau :
    tau (stripped H a b c) = tau (del H (middle a b c)) + 1 := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (H := stripped H a b c)
    (s.st.ha.mono sdiff_subset).edges_nonempty
  have := (s.stripped_limit hk ck).1
  have := s.raw_lower
  have := s.drop
  omega

end FailedThree
end JSP621.Score
