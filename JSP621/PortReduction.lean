module
public import JSP621.PortLeaf

/-! A reduction of the ordinary exterior may discard old edges.
Use the critical system after deleting r to count the components
missing both arms. Their only links there are discarded old edges. -/
@[expose] public section
namespace JSP621.Score.PortCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C K D : System α} {f l : Finset α} {r s t : α}
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
variable (a : PortCut N C r s t f l)
include a

theorem charged (first : FirstQ H) (sz : size N < size H) (cl : ClassQ J)
    (rob : Robust N) (hk : K ⊆ M) (ck : Critical K) (hd : D ∈ comps K)
    (arm : f ∈ D ∨ l ∈ D) :
    6 * value unitCost D ≤ 2 * ((outerPositions N K W D).card : ℤ) + 6 := by
  have dm := (isClosedIn_of_mem_comps hd).1.trans hk
  have dn := dm.trans a.mn
  have kn := (cl.1.mono (hk.trans a.msub)).edges_nonempty
  have core := first.smaller D (cl.sub (dm.trans a.msub))
    ((size_sub dn).trans_lt sz) D (Subset.refl _) (ck.component kn hd) (component_connected kn hd)
  obtain ⟨Q,hq⟩ := exists_maximizing D D
  have sm : ∀ x ∈ ({s,t} : Finset α), deg D x ≤ 1 :=
    fun _ hx => (E757.deg_mono dm _).trans (a.leaves _ hx)
  have bad : ¬ Compatible D := by
    rcases arm with h|h
    · exact leaf_not_compatible h a.sf (a.lin.card3 _ (dn h)) fun e he se =>
        card_le_one.mp (sm s (by simp)) _ (mem_filter.mpr ⟨he,se⟩) _ (mem_filter.mpr ⟨h,a.sf⟩)
    exact leaf_not_compatible h a.tl (a.lin.card3 _ (dn h)) fun e he te =>
      card_le_one.mp (sm t (by simp)) _ (mem_filter.mpr ⟨he,te⟩) _ (mem_filter.mpr ⟨h,a.tl⟩)
  have le := (core Q hq).1.resolve_right fun q => bad q.2.2
  let F := fun b : Occ α => positions (N \ D) b.2
  have pay : ∀ b ∈ Q, score D b.1 b.2 + 1 ≤ (F b).card := by
    intro b hb
    have vb := hq.1.1 b hb
    have hi := rob b ⟨vb.1.trans dn,vb.1.trans dn,vb.2.2⟩
    rw [positions_add dn vb.1] at hi
    have pos := hq.2.1 b hb
    unfold score at pos ⊢
    unfold F
    omega
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ←card_biUnion (disjoint_positions (N \ D) hq.1.2)] at agg
  have sub : Q.biUnion F ⊆ outerPositions N K W D := by
    intro p hp
    obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hp
    have vb := hq.1.1 b hb
    obtain ⟨he,hx⟩ := mem_sigma.mp (component_positions (H:=N) hd (positions_subset _ vb.support hp))
    have xb := (mem_inter.mp (mem_sigma.mp hp).2).2
    have high := vb.degree xb
    have out := (mem_union.mp (a.vertsM (verts_mono dm (vb.support xb)))).resolve_left fun h =>
      high.not_gt (Nat.lt_succ_of_le (sm _ h))
    exact mem_sigma.mpr ⟨he,mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_inter.mpr ⟨(mem_inter.mp hx).2,out⟩⟩⟩
  have bound : amount D Q + Q.card ≤ (outerPositions N K W D).card :=
    agg.trans (card_le_card sub)
  have : amount D Q ≤ 2 * Q.card := total_le_twice D Q Prod.fst Prod.snd
  unfold excess at le
  omega

theorem reduction (first : FirstQ H) (sz : size N < size H) (cl : ClassQ J)
    (cr : Critical N) (co : Connected N) (rob : Robust N)
    (cj : Critical J) (dj : Connected J) (hk : K ⊆ M) (ck : Critical K)
    (fk : f ∈ K) (lk : l ∈ K) (heavy : 2 + 2 * ((B \ K).card : ℤ) ≤ value unitCost K) :
    K = M := by
  have kn := (cl.1.mono (hk.trans a.msub)).edges_nonempty
  let P := (comps K).filter fun A => f ∉ A ∧ l ∉ A
  let U := comps K \ P
  have hp : P ⊆ comps K := filter_subset _ _
  have hu : U ⊆ comps K := sdiff_subset
  have off : ∀ A ∈ P, A ⊆ B ∧ A ⊂ J ∧ A ⊂ N := by
    intro A cp
    obtain ⟨hc,nf,nl⟩ := mem_filter.mp cp
    have dm := (isClosedIn_of_mem_comps hc).1.trans hk
    have sub : A ⊆ B := by
      intro e he
      have hm := dm he
      simp only [mem_insert] at hm
      rcases hm with rfl|rfl|hem
      · contradiction
      · contradiction
      exact hem
    exact ⟨sub,⟨dm.trans a.msub,fun rev => nf (rev (a.msub (mem_insert_self _ _)))⟩,
      dm.trans a.mn,fun rev => nf (rev (a.mn (mem_insert_self _ _)))⟩
  have piece : ∀ A ∈ comps K, ∃ k : ℕ, (A ∈ P → HasCapacity J A k) ∧ (A ∉ P → k = 2) ∧
      6 * value unitCost A ≤ 2 * ((outerPositions N K W A).card : ℤ) + 3 * k := by
    intro A hc
    by_cases cp : A ∈ P
    · obtain ⟨k,_,slots,le⟩ := exterior_charge first a.lin cr co rob sz.le
        (cl.sub (off _ cp).2.1.1) (off _ cp).2.2 (ck.component kn hc) (component_connected kn hc)
      refine ⟨k,fun _ Y hy => slots.capacity Y (hy.trans ?_),fun h => (h cp).elim,?_⟩
      · intro i hi
        obtain ⟨hm,touch⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨del_subset _ _ (mem_sdiff.mp hm).1,
          (mem_sdiff.mp hm).2⟩,touch⟩
      have sub : incidences N A ⊆ outerPositions N K W A := by
        unfold outerPositions
        rw [inter_eq_left.mpr ((verts_mono (off _ cp).1).trans a.out_sub)]
        exact component_positions hc
      have := card_le_card sub
      omega
    have arm : f ∈ A ∨ l ∈ A := by
      by_contra h
      exact cp (mem_filter.mpr ⟨hc,not_or.mp h⟩)
    exact ⟨2,fun p => (cp p).elim,fun _ => rfl,by
      have := a.charged first sz cl rob hk ck hc arm
      omega⟩
  choose! c data using piece
  have side : P = ∅ ∨ (∑ A ∈ P, c A) < (B \ K).card := by
    rcases P.eq_empty_or_nonempty with pe|ne
    · exact Or.inl pe
    have strict := strict_matching dj cl.1.edges_nonempty cj _ c ne
      (fun _ cp => ⟨nonempty_of_mem_comps (hp cp),(off _ cp).2.1⟩)
      (fun _ cp _ dp => disjoint_verts_of_comps (hp cp) (hp dp))
      (fun _ cp => (data _ (hp cp)).1 cp)
    apply Or.inr
    refine strict.trans_le (card_le_card ?_)
    intro e he
    obtain ⟨A,cp,ec⟩ := mem_biUnion.mp he
    obtain ⟨ej,nk⟩ := mem_sdiff.mp (surviving_links J K (mem_biUnion.mpr ⟨A,hp cp,ec⟩))
    obtain ⟨z,hz⟩ := (mem_filter.mp ec).2
    rw [←a.shape] at ej
    have em := (mem_union.mp ej).resolve_left fun ex =>
      disjoint_left.mp a.fresh (verts_mono (off _ cp).1 (mem_inter.mp hz).2)
        (verts_mono (del_subset _ _) (mem_verts_of_mem ex (mem_inter.mp hz).1))
    simp only [mem_insert] at em
    rcases em with rfl|rfl|eb
    · contradiction
    · contradiction
    exact mem_sdiff.mpr ⟨eb,nk⟩
  have total : U.card * 2 + (∑ C ∈ P, c C) = ∑ C ∈ comps K, c C := by
    have eq : (∑ C ∈ U, c C) = U.card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ U, c C = 2 from fun C h =>
        (data _ (hu h)).2.1 (mem_sdiff.mp h).2),sum_const,smul_eq_mul]
    rw [← eq]
    exact sum_sdiff hp
  have arm : ∀ C ∈ U, f ∈ C ∨ l ∈ C := by
    intro C hc
    by_contra h
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hu hc,not_or.mp h⟩)
  have unique : ∀ e, ((comps K).filter (e ∈ ·)).card ≤ 1 := by
    intro e
    apply card_le_one.mpr
    intro C hc D hd
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    obtain ⟨hd,ed⟩ := mem_filter.mp hd
    by_contra ne
    exact disjoint_left.mp (disjoint_of_comps kn hc hd ne) ec ed
  have cu : U.card ≤ 2 := by
    have split : U ⊆ (comps K).filter (f ∈ ·) ∪ (comps K).filter (l ∈ ·) := by
      intro C hc
      exact mem_union.mpr ((arm C hc).imp (fun h => mem_filter.mpr ⟨hu hc,h⟩)
        (fun h => mem_filter.mpr ⟨hu hc,h⟩))
    exact ((card_le_card split).trans (card_union_le _ _)).trans
      (Nat.add_le_add (unique _) (unique _))
  have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at agg
  have bound := ext_total a.lin a.mn a.arm_gap.1 fk lk
  have empty : (B \ K).card = 0 := by
    rcases side with pe|lt
    · rw [pe,sum_empty] at total
      omega
    omega
  exact Subset.antisymm hk (insert_subset fk (insert_subset lk
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp empty))))

end JSP621.Score.PortCut
