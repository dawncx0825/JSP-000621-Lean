module
public import JSP621.ExteriorLower
public import JSP621.LeafTransfer

/-! Section 9.1. Charge an exterior packing in the original system.
The old arms are retained. Only incidences on the omitted third arm
and on discarded exterior edges are counted. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Leaf
variable {α : Type*} [DecidableEq α] {H N K B C : System α} {W f l : Finset α}
  {x y t : α}

def outerPositions (N K : System α) (W : Finset α) (C : System α) :=
  positions (N \ K) (verts C ∩ W)

private theorem ext_total (lin : IsL3 N) (s : insert f (insert l B) ⊆ N)
    (pos : (positions (N \ insert f (insert l B)) W).card ≤ 2)
    (fk : f ∈ K) (lk : l ∈ K) :
    ∑ C ∈ comps K, (outerPositions N K W C).card ≤ 2 + 3 * (B \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint (outerPositions N K W) :=
    disjoint_positions (N \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ W) from fun _ hc _ hb ne =>
        (disjoint_verts_of_comps hc hb ne).mono inter_subset_left inter_subset_left)
  rw [← card_biUnion dis]
  have sub : (comps K).biUnion (outerPositions N K W) ⊆
      positions (N \ insert f (insert l B)) W ∪ positions (B \ K) W := by
    intro p hp
    obtain ⟨C,_,hc⟩ := mem_biUnion.mp hp
    obtain ⟨he,hy⟩ := mem_sigma.mp hc
    obtain ⟨eh,nk⟩ := mem_sdiff.mp he
    have hy' := inter_subset_inter (Subset.refl _) inter_subset_right hy
    by_cases eb : p.1 ∈ B
    · exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eb,nk⟩,hy'⟩)
    refine mem_union_left _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eh,?_⟩,hy'⟩)
    intro m
    rcases mem_insert.mp m with m|m
    · exact nk (m.symm ▸ fk)
    exact nk (((mem_insert.mp m).resolve_right eb).symm ▸ lk)
  have extra : (positions (B \ K) W).card ≤ 3 * (B \ K).card := by
    rw [positions,card_sigma]
    have cnt : ∑ e ∈ B \ K, (e ∩ W).card ≤ ∑ _e ∈ B \ K, 3 :=
      sum_le_sum fun e he => (card_le_card inter_subset_left).trans
        (lin.card3 e (s (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp he).1)))).le
    simpa [mul_comm] using cnt
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add pos extra)

private theorem ext_special (h : FirstQ H) (rob : Robust N)
    (d : Data B f l x y t) (cl : ClassQ (swap B f l x y t)) (sm : size (swap B f l x y t) < size H)
    (s : insert f (insert l B) ⊆ N) (v : verts B ⊆ W) (out : f.erase x ∪ l.erase y ⊆ W)
    (hk : K ⊆ swap B f l x y t) (ck : Critical K)
    (hc : C ∈ comps K) (arm : f ∈ C ∨ l ∈ C) :
    6 * value unitCost C ≤ 6 + 2 * ((outerPositions N K W C).card : ℤ) := by
  have cs := (isClosedIn_of_mem_comps hc).1.trans hk
  have kn := (cl.1.mono hk).edges_nonempty
  have core := h.smaller _ cl sm C cs (ck.component kn hc) (component_connected kn hc)
  obtain ⟨Q,hq⟩ := exists_maximizing (swap B f l x y t) C
  have bad : ¬ Compatible C := by
    by_cases tab : {t,x,y} ∈ C
    · exact d.incompatible cs tab
    have old : C ⊆ insert f (insert l B) := fun _ he =>
      (mem_insert.mp (cs he)).resolve_left fun e => tab (e ▸ he)
    have deg1 : ∀ z ∈ ({t,x,y} : Finset α), deg C z ≤ 1 :=
      fun z hz => (E757.deg_mono old z).trans (d.small hz)
    rcases arm with fc|lc
    · exact leaf_not_compatible fc d.xf (cl.1.1.card3 _ (cs fc)) fun _ he hz =>
        card_le_one.mp (deg1 x (by simp)) _ (mem_filter.mpr ⟨he,hz⟩) _ (mem_filter.mpr ⟨fc,d.xf⟩)
    exact leaf_not_compatible lc d.yl (cl.1.1.card3 _ (cs lc)) fun _ he hz =>
      card_le_one.mp (deg1 y (by simp)) _ (mem_filter.mpr ⟨he,hz⟩) _ (mem_filter.mpr ⟨lc,d.yl⟩)
  have bound := (core Q hq).1.resolve_right (fun h => bad h.2.2)
  let D := fun a : Occ α => positions (N \ C) a.2
  have sub : Q.biUnion D ⊆ outerPositions N K W C := by
    intro p hp
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    have hv := hq.1.1 a ha
    obtain ⟨old,dis⟩ := d.restrict cs hv
    have hv' : Valid N (insert f (insert l B)) a := ⟨old.trans s,old,hv.2.2⟩
    obtain ⟨he,hz⟩ := mem_sigma.mp (component_positions (H:=N) hc (positions_subset _ hv.support hp))
    have pa := (mem_inter.mp (mem_sigma.mp hp).2).2
    have off := disjoint_left.mp dis pa
    have geom := hv'.support pa
    rw [verts_insert,verts_insert] at geom
    refine mem_sigma.mpr ⟨he,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_inter.mpr
      ⟨(mem_inter.mp hz).2,?_⟩⟩⟩
    rcases mem_union.mp geom with h|h
    · exact out (mem_union_left _ (mem_erase.mpr ⟨fun e => off (by simp [e]),h⟩))
    rcases mem_union.mp h with h|h
    · exact out (mem_union_right _ (mem_erase.mpr ⟨fun e => off (by simp [e]),h⟩))
    exact v h
  have pay : ∀ a ∈ Q, score C a.1 a.2 + 1 ≤ (D a).card := by
    intro a ha
    have hv := hq.1.1 a ha
    have old := (d.restrict cs hv).1.trans s
    have lo := rob a ⟨old,old,hv.2.2⟩
    have inc : positions (N \ a.1) a.2 ⊆ positions (C \ a.1) a.2 ∪ D a := by
      intro p hp
      obtain ⟨he,hz⟩ := mem_sigma.mp hp
      by_cases hc : p.1 ∈ C
      · exact mem_union_left _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hc,(mem_sdiff.mp he).2⟩,hz⟩)
      exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hc⟩,hz⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    have := hq.2.1 a ha
    unfold score at this ⊢
    omega
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at agg
  have ds : (Q : Set (Occ α)).PairwiseDisjoint D := disjoint_positions _ hq.1.2
  rw [← card_biUnion ds] at agg
  change amount C Q + Q.card ≤ _ at agg
  have := card_le_card sub
  have two : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  unfold excess at bound
  omega

private theorem ext_aggregate (h : FirstQ H) (lin : IsL3 N) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H)
    (d : Data B f l x y t) (cl : ClassQ (swap B f l x y t))
    (sm : size (swap B f l x y t) < size H)
    (s : insert f (insert l B) ⊆ N) (v : verts B ⊆ W)
    (out : f.erase x ∪ l.erase y ⊆ W)
    (pos : (positions (N \ insert f (insert l B)) W).card ≤ 2)
    (lk : (links N B \ {f,l}).card ≤ 1)
    (hk : K ⊆ swap B f l x y t) (ck : Critical K) (fk : f ∈ K) (lkK : l ∈ K) :
    6 * value unitCost K ≤ 16 + 9 * ((B \ K).card : ℤ) ∧
    ({t,x,y} ∈ K → 6 * value unitCost K ≤ 10 + 9 * ((B \ K).card : ℤ)) := by
  have kn := (cl.1.mono hk).edges_nonempty
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [lin.card3 _ he];decide)
  let P := (comps K).filter fun C => f ∉ C ∧ l ∉ C
  let U := comps K \ P
  have hp : P ⊆ comps K := filter_subset _ _
  have hu : U ⊆ comps K := sdiff_subset
  have off : ∀ C ∈ P, C ⊆ B ∧ C ⊂ N := by
    intro C cp
    obtain ⟨hc,nf,nl⟩ := mem_filter.mp cp
    have cb : C ⊆ B := by
      intro e he
      have m := hk ((isClosedIn_of_mem_comps hc).1 he)
      simp only [swap,mem_insert] at m
      rcases m with rfl|rfl|rfl|m
      · exact False.elim (nf ((isClosedIn_of_mem_comps hc).2 _ fk
          (not_disjoint_iff.mpr ⟨x,d.xf,mem_verts_of_mem he (by simp)⟩)))
      · exact False.elim (nf he)
      · exact False.elim (nl he)
      exact m
    exact ⟨cb,fun _ he => s (mem_insert_of_mem (mem_insert_of_mem (cb he))),
      fun ns => nf (ns (s (mem_insert_self _ _)))⟩
  have piece : ∀ C ∈ comps K, ∃ k : ℕ, (C ∈ P → Slots N C k) ∧ (C ∉ P → k = 2) ∧
      6 * value unitCost C ≤ 2 * ((outerPositions N K W C).card : ℤ) + 3 * k := by
    intro C hc
    by_cases cp : C ∈ P
    · obtain ⟨k,_,slots,le⟩ := exterior_charge h lin cr co rob sn
        (cl.sub ((isClosedIn_of_mem_comps hc).1.trans hk)) (off _ cp).2
        (ck.component kn hc) (component_connected kn hc)
      refine ⟨k,fun _ => slots,fun h => (h cp).elim,?_⟩
      have sub : incidences N C ⊆ outerPositions N K W C := by
        unfold outerPositions
        rw [inter_eq_left.mpr ((verts_mono (off _ cp).1).trans v)]
        exact component_positions hc
      have := card_le_card sub
      omega
    have arm : f ∈ C ∨ l ∈ C := by
      by_contra a
      exact cp (mem_filter.mpr ⟨hc,not_or.mp a⟩)
    have := ext_special h rob d cl sm s v out hk ck hc arm
    exact ⟨2,fun p => (cp p).elim,fun _ => rfl,by omega⟩
  choose! c data using piece
  have side : (∑ C ∈ P, c C) ≤ (B \ K).card := by
    rcases P.eq_empty_or_nonempty with pe|ne
    · rw [pe,sum_empty]
      exact Nat.zero_le _
    have strict := strict_matching co hn cr _ c ne
      (fun _ cp => ⟨nonempty_of_mem_comps (hp cp),(off _ cp).2⟩)
      (fun _ cp _ dp => disjoint_verts_of_comps (hp cp) (hp dp))
      (fun _ cp => ((data _ (hp cp)).1 cp).capacity)
    have sub : P.biUnion (links N) ⊆ (links N B \ {f,l}) ∪ (B \ K) := by
      intro e he
      obtain ⟨C,cp,ec⟩ := mem_biUnion.mp he
      obtain ⟨en,nk⟩ := mem_sdiff.mp (surviving_links N K (mem_biUnion.mpr ⟨C,hp cp,ec⟩))
      by_cases eb : e ∈ B
      · exact mem_union_right _ (mem_sdiff.mpr ⟨eb,nk⟩)
      obtain ⟨z,hz⟩ := (mem_filter.mp ec).2
      refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨en,eb⟩,
        z,inter_subset_inter (Subset.refl _) (verts_mono (off _ cp).1) hz⟩,?_⟩)
      intro m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact nk fk
      exact nk lkK
    have := (card_le_card sub).trans (card_union_le _ _)
    exact Nat.le_of_lt_succ (strict.trans_le (this.trans (by omega)))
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
  have bound := ext_total lin s pos fk lkK
  refine ⟨by omega,fun tk => ?_⟩
  have sub : U ⊆ (comps K).filter ({t,x,y} ∈ ·) := by
    intro C hc
    refine mem_filter.mpr ⟨hu hc,(isClosedIn_of_mem_comps (hu hc)).2 _ tk ?_⟩
    rcases arm C hc with fc|lc
    · exact not_disjoint_iff.mpr ⟨x,by simp,mem_verts_of_mem fc d.xf⟩
    exact not_disjoint_iff.mpr ⟨y,by simp,mem_verts_of_mem lc d.yl⟩
  have := (card_le_card sub).trans (unique _)
  omega

private theorem ext_test (h : FirstQ H) (lin : IsL3 N) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H)
    (d : Data B f l x y t) (cl : ClassQ (swap B f l x y t))
    (sm : size (swap B f l x y t) < size H)
    (s : insert f (insert l B) ⊆ N) (v : verts B ⊆ W)
    (out : f.erase x ∪ l.erase y ⊆ W)
    (pos : (positions (N \ insert f (insert l B)) W).card ≤ 2)
    (lk : (links N B \ {f,l}).card ≤ 1) (low : -7 ≤ ambient B W)
    (hk : K ⊆ swap B f l x y t) (tk : tau K = tau (swap B f l x y t)) (ck : Critical K) :
    ambient B W ≤ -5 ∧ {t,x,y} ∈ K := by
  have bn : ∀ e ∈ B, e.Nonempty := fun _ he =>
    cl.1.edges_nonempty _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem he)))
  have cost := d.tau_swap bn
  obtain ⟨fk,lkK⟩ := d.arms_essential bn hk tk
  obtain ⟨lo,hi⟩ := ext_aggregate h lin cr co rob sn d cl sm s v out pos lk hk ck fk lkK
  have cover : verts (insert f (insert l B)) ⊆ insert x (insert y W) := by
    rw [verts_insert,verts_insert]
    intro z hz
    simp only [mem_insert]
    rcases mem_union.mp hz with zf|hz
    · by_cases m : z = x
      · exact Or.inl m
      exact Or.inr (Or.inr (out (mem_union_left _ (mem_erase.mpr ⟨m,zf⟩))))
    rcases mem_union.mp hz with zl|zb
    · by_cases m : z = y
      · exact Or.inr (Or.inl m)
      exact Or.inr (Or.inr (out (mem_union_right _ (mem_erase.mpr ⟨m,zl⟩))))
    exact Or.inr (Or.inr (v zb))
  have ek := card_sdiff_add_card_inter B K
  have ke := card_sdiff_add_card_inter K B
  rw [inter_comm K B] at ke
  have := card_insert_le x (insert y W)
  have := card_insert_le y W
  have ed : ({f,l} : System α).card ≤ 2 :=
    (card_insert_le f {l}).trans (by simp)
  unfold ambient at low ⊢
  rw [ordinary_value] at lo hi
  by_cases m : {t,x,y} ∈ K
  · refine ⟨?_,m⟩
    have sup : verts (swap B f l x y t) ⊆ insert t (insert x (insert y W)) := by
      rw [swap,verts_insert]
      exact union_subset (by simp) (cover.trans (subset_insert _ _))
    have := card_le_card ((verts_mono hk).trans sup)
    have := card_insert_le t (insert x (insert y W))
    have sub : K \ B ⊆ insert {t,x,y} {f,l} := by
      intro e he
      obtain ⟨he,nb⟩ := mem_sdiff.mp he
      have z := hk he
      simpa [swap,nb] using z
    have := (card_le_card sub).trans (card_insert_le _ _)
    specialize hi m
    omega
  have old : K ⊆ insert f (insert l B) := fun _ he =>
    (mem_insert.mp (hk he)).resolve_left fun e => m (e ▸ he)
  have := card_le_card ((verts_mono old).trans cover)
  have sub : K \ B ⊆ {f,l} := by
    intro e he
    obtain ⟨he,nb⟩ := mem_sdiff.mp he
    simpa [nb] using old he
  have := card_le_card sub
  omega

theorem exterior_upper (h : FirstQ H) (lin : IsL3 N) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H)
    (d : Data B f l x y t) (cl : ClassQ (swap B f l x y t))
    (sm : size (swap B f l x y t) < size H)
    (s : insert f (insert l B) ⊆ N) (v : verts B ⊆ W)
    (out : f.erase x ∪ l.erase y ⊆ W)
    (pos : (positions (N \ insert f (insert l B)) W).card ≤ 2)
    (lk : (links N B \ {f,l}).card ≤ 1) (low : -7 ≤ ambient B W) :
    ambient B W ≤ -5 ∧ tau (insert f (insert l B)) = tau B + 1 := by
  have mn := cl.1.edges_nonempty
  have jm : insert f (insert l B) ⊆ swap B f l x y t := subset_insert _ _
  have bj : B ⊆ insert f (insert l B) := fun _ he =>
    mem_insert_of_mem (mem_insert_of_mem he)
  have jn := (cl.1.mono jm).edges_nonempty
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical mn
  refine ⟨(ext_test h lin cr co rob sn d cl sm s v out pos lk low hk tk ck).1,?_⟩
  have strict : tau B < tau (insert f (insert l B)) := by
    obtain ⟨U,hu,-⟩ := exists_tauSet jn
    have hb : IsTransversal B U := fun _ he => hu.1 _ (bj he)
    have := tau_le_card hb
    have := hu.2
    by_contra! le
    have hm : IsTauSet B U := ⟨hb,by omega⟩
    obtain ⟨z,hz⟩ := hu.1 f (mem_insert_self _ _)
    obtain ⟨zf,zu⟩ := mem_inter.mp hz
    exact d.miss z (mem_union_left _ zf) ⟨U,hm,zu⟩
  have lim := tau_mono mn jm
  have := d.tau_swap ((cl.1.mono (bj.trans jm)).edges_nonempty)
  by_contra ne
  have eq : tau (insert f (insert l B)) = tau (swap B f l x y t) := by omega
  obtain ⟨L,hl,tl,cl'⟩ := reduce_critical jn
  have tab := (ext_test h lin cr co rob sn d cl sm s v out pos lk low
    (hl.trans jm) (tl.trans eq) cl').2
  exact d.fresh_leaf (mem_verts_of_mem (hl tab) (by simp))

end JSP621.Score
