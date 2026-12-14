module
public import JSP621.P3Arm

/-!
For the special component, every protected contact outside G must be
at the common point x. There is at most one such position and there is
none when numerical equality forces the packing to be intact.
-/
@[expose] public section
namespace JSP621.Score.P3Arm
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G K C : System α} {x a : α} {f j : Finset α}

theorem strict (d : P3Arm H G f j x a) : insert f (insert j G) ⊂ H := by
  refine ⟨d.subH,fun rev => ?_⟩
  have s : H.filter (x ∈ ·) ⊆ {f,j} := by
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    have := rev he
    simp only [mem_insert,mem_singleton] at this ⊢
    exact this.imp_right (fun h => h.resolve_right (fun eg => d.fresh (mem_verts_of_mem eg xe)))
  have := card_le_card s
  rw [card_pair d.ne] at this
  exact (show ¬ deg H x ≤ 2 by rw [d.dx];decide) this

theorem pos_local (d : P3Arm H G f j x a) (ha : IsL3 H) (fk : f ∈ K) (jk : j ∈ K) :
    ∑ C ∈ comps K, (rawPos H G K C).card ≤ 2 + 3 * (G \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint (rawPos H G K) :=
    disjoint_positions (H \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ verts G) from fun _ hc _ hb ne =>
        (disjoint_verts_of_comps hc hb ne).mono inter_subset_left inter_subset_left)
  rw [← card_biUnion dis]
  have sub : (comps K).biUnion (rawPos H G K) ⊆
      positions (H \ insert f (insert j G)) (verts G) ∪ positions (G \ K) (verts G) := by
    intro p hp
    obtain ⟨C,_,hc⟩ := mem_biUnion.mp hp
    obtain ⟨he,hy⟩ := mem_sigma.mp hc
    obtain ⟨eh,nk⟩ := mem_sdiff.mp he
    have hy' := inter_subset_inter (Subset.refl _) inter_subset_right hy
    by_cases eg : p.1 ∈ G
    · exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eg,nk⟩,hy'⟩)
    refine mem_union_left _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eh,?_⟩,hy'⟩)
    intro m
    rcases mem_insert.mp m with m|m
    · exact nk (m.symm ▸ fk)
    exact nk (((mem_insert.mp m).resolve_right eg).symm ▸ jk)
  have extra : (positions (G \ K) (verts G)).card ≤ 3 * (G \ K).card := by
    rw [positions,card_sigma]
    have cnt : ∑ e ∈ G \ K, (e ∩ verts G).card ≤ ∑ _e ∈ G \ K, 3 :=
      sum_le_sum (fun e he => (card_le_card inter_subset_left).trans
        (ha.card3 e (d.sub (mem_sdiff.mp he).1)).le)
    simpa [mul_comm] using cnt
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add d.budget extra)

theorem special_local (d : P3Arm H G f j x a) (h : EssentialStage H x) (rob : Robust H)
    (ih : ∀ C ⊆ insert f (insert j G), Critical C → Connected C → Core unitCost H C)
    (hk : K ⊆ insert f (insert j G)) (ck : Critical K)
    (hc : C ∈ comps K) (fc : f ∈ C) (jc : j ∈ C) :
    6 * value unitCost C ≤ 7 + 2 * ((rawPos H G K C).card : ℤ) := by
  have sub := (isClosedIn_of_mem_comps hc).1
  have sc : C ⊂ H := lt_of_le_of_lt (sub.trans hk) d.strict
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (d.subH (hk he))
  have cn : ∀ e ∈ C, e.Nonempty := fun _ he => h.hn _ (sc.1 he)
  have cc := ck.component kn hc
  have co := component_connected kn hc
  have leaf : ∀ e ∈ C, a ∈ e → e = f := by
    intro e he ae
    exact (mem_insert.mp (hk (sub he))).resolve_right fun hm =>
      (mem_insert.mp hm).elim (fun eq => d.aj (eq ▸ ae))
        (fun eg => d.newLeaf (mem_verts_of_mem eg ae))
  have da : deg C a ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    (leaf _ (mem_filter.mp hi).1 (mem_filter.mp hi).2).trans
      (leaf _ (mem_filter.mp hj).1 (mem_filter.mp hj).2).symm
  have inc := leaf_not_compatible fc d.af (h.lin.card3 _ (sc.1 fc)) leaf
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have num := ih C (sub.trans hk) cc co Q hq
  have bound := num.1.resolve_right (fun t => inc t.2.2)
  have two : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  let V := fun u : Occ α => positions (H \ C) u.2
  have count : amount C Q + Q.card ≤ (Q.biUnion V).card := by
    have sm : ∑ u ∈ Q, (score C u.1 u.2 + 1) ≤ ∑ u ∈ Q, (V u).card := by
      apply sum_le_sum
      intro u hu
      have v := hq.1.1 u hu
      have hm := rob u (v.mono sc.1)
      rw [positions_add sc.1 v.2.1] at hm
      have := hq.2.1 u hu
      unfold V
      unfold score at this ⊢
      omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sm
    rw [card_biUnion (show (Q : Set (Occ α)).PairwiseDisjoint V from
      disjoint_positions _ hq.1.2)]
    exact sm
  have outside : ∀ p ∈ Q.biUnion V, p ∉ rawPos H G K C →
      p.2 = x ∧ p.1 ∈ H \ K ∧ p.2 ∈ p.1 ∧ ∃ u ∈ Q, x ∈ u.2 := by
    intro p hp off
    obtain ⟨u,hu,pm⟩ := mem_biUnion.mp hp
    have v := hq.1.1 u hu
    have pi := component_positions (H:=H) hc (positions_subset _ v.support pm)
    obtain ⟨pe,pv⟩ := mem_sigma.mp pi
    have ng : p.2 ∉ verts G := fun pg => off (mem_sigma.mpr ⟨pe,mem_inter.mpr
      ⟨(mem_inter.mp pv).1,mem_inter.mpr ⟨(mem_inter.mp pv).2,pg⟩⟩⟩)
    have pu := (mem_inter.mp (mem_sigma.mp pm).2).2
    have na : p.2 ≠ a := by
      intro eq
      have := v.degree (eq ▸ pu : a ∈ u.2)
      omega
    have eq : p.2 = x := by
      have vv := verts_mono (sub.trans hk) (mem_inter.mp pv).2
      rw [verts_insert,verts_insert,← union_assoc] at vv
      exact (mem_insert.mp (d.support ((mem_union.mp vv).resolve_right ng))).resolve_right
        (fun h => (mem_insert.mp h).elim na ng)
    exact ⟨eq,pe,(mem_inter.mp pv).1,u,hu,eq ▸ pu⟩
  let L := Q.biUnion V \ rawPos H G K C
  have sum := card_sdiff_add_card_inter (Q.biUnion V) (rawPos H G K C)
  have le := card_le_card (inter_subset_right (s₁:=Q.biUnion V) (s₂:=rawPos H G K C))
  by_cases tie : excess (value unitCost C) (amount C Q) = 2
  · have empty : Q.biUnion V ⊆ rawPos H G K C := by
      intro p hp
      by_contra bad
      obtain ⟨_,_,_,u,hu,xu⟩ := outside p hp bad
      have full := num.2 tie u hu
      have v := hq.1.1 u hu
      have fin : f ∈ u.1 := (v.intact_iff full fc).mpr
        (not_disjoint_iff.mpr ⟨x,d.xf,xu⟩)
      have ae : a ∈ verts u.1 \ u.2 := mem_sdiff.mpr ⟨mem_verts_of_mem fin d.af,
        fun au => by have := v.degree au;omega⟩
      have := intact_end_degree unitCost (fun _ _ => le_rfl) co cn cc
        (fun e he => (h.lin.card3 e (sc.1 he)).le) (fun D hd => ih D ((hd.1.trans sub).trans hk))
        ((nonnegative_iff hq).mpr (by omega)) v full ae
      omega
    have := card_le_card empty
    unfold excess at tie
    omega
  have small : (Q.biUnion V \ rawPos H G K C).card ≤ 1 := by
    let X := (H \ K).filter (x ∈ ·)
    have rem : X ⊆ (H.filter (x ∈ ·)) \ {f,j} := by
      intro e he
      obtain ⟨he,xe⟩ := mem_filter.mp he
      obtain ⟨eh,nk⟩ := mem_sdiff.mp he
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨eh,xe⟩,?_⟩
      intro t
      rcases mem_insert.mp t with rfl|t
      · exact nk (sub fc)
      exact nk ((mem_singleton.mp t).symm ▸ sub jc)
    have pair : ({f,j} : System α) ⊆ H.filter (x ∈ ·) :=
      insert_subset (mem_filter.mpr ⟨d.first,d.xf⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨d.second,d.xj⟩))
    have smallX := card_le_card rem
    rw [card_sdiff_of_subset pair,card_pair d.ne,show (H.filter (x ∈ ·)).card = 3 from d.dx] at smallX
    have incl : L ⊆ X.image (fun e => (⟨e,x⟩ : Position α)) := by
      intro p hp
      obtain ⟨hp,no⟩ := mem_sdiff.mp hp
      obtain ⟨eq,pe,px,_⟩ := outside p hp no
      exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨pe,eq ▸ px⟩,Sigma.ext rfl (heq_of_eq eq.symm)⟩
    exact ((card_le_card incl).trans card_image_le).trans smallX
  unfold excess at tie bound
  omega

theorem pos_total (d : P3Arm H G f j x a) (ha : InA H) (fk : f ∈ K) (jk : j ∈ K) :
    ∑ C ∈ comps K, (rawPos H G K C).card ≤ 2 + 3 * (G \ K).card :=
  d.pos_local ha.1 fk jk

theorem special (d : P3Arm H G f j x a) (h : FirstQ H) (rob : Robust H)
    (hk : K ⊆ insert f (insert j G)) (ck : Critical K)
    (hc : C ∈ comps K) (fc : f ∈ C) (jc : j ∈ C) :
    6 * value unitCost C ≤ 7 + 2 * ((rawPos H G K C).card : ℤ) :=
  d.special_local (h.stage (mem_verts_of_mem d.first d.xf)) rob
    (fun C sc => h.ih C (lt_of_le_of_lt sc d.strict)) hk ck hc fc jc

end JSP621.Score.P3Arm
