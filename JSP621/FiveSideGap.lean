module
public import JSP621.MixClass

/-! A family with edges on two sides and at most one separating
vertex has gap at least three if it reaches beyond that vertex on
both sides. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {G J : System α} {x y z : α} {L T : Finset α}

theorem side_gap (cl : ClassQ G) (sub : J ⊆ G)
    (mono : ∀ e ∈ J, ∀ t ∈ e, t ≠ z → ∀ u ∈ e, u ≠ z → (t ∈ L ↔ u ∈ L))
    (xj : x ∈ verts J) (xl : x ∈ L) (xz : x ≠ z)
    (yj : y ∈ verts J) (yl : y ∉ L) (yz : y ≠ z) :
    J.card + 3 ≤ (verts J).card := by
  let A := J.filter fun e => (e.erase z ∩ L).Nonempty
  let B := J \ A
  have aj : A ⊆ J := filter_subset _ _
  have bj : B ⊆ J := sdiff_subset
  have av : ∀ p ∈ verts A, p ≠ z → p ∈ L := by
    intro p hp ne
    obtain ⟨e,ha,pe⟩ := in_verts_iff.mp hp
    obtain ⟨ej,t,ht⟩ := mem_filter.mp ha
    obtain ⟨te,tl⟩ := mem_inter.mp ht
    exact (mono _ ej _ (mem_erase.mp te).2 (mem_erase.mp te).1 _ pe ne).mp tl
  have bv : ∀ p ∈ verts B, p ≠ z → p ∉ L := by
    intro p hp ne pl
    obtain ⟨e,hb,pe⟩ := in_verts_iff.mp hp
    obtain ⟨ej,na⟩ := mem_sdiff.mp hb
    exact na (mem_filter.mpr ⟨ej,p,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,pe⟩,pl⟩⟩)
  have an : A.Nonempty := by
    obtain ⟨e,ej,xe⟩ := in_verts_iff.mp xj
    exact ⟨e,mem_filter.mpr ⟨ej,x,mem_inter.mpr ⟨mem_erase.mpr ⟨xz,xe⟩,xl⟩⟩⟩
  have bn : B.Nonempty := by
    obtain ⟨e,ej,ye⟩ := in_verts_iff.mp yj
    exact ⟨e,mem_sdiff.mpr ⟨ej,fun h => yl (av y (mem_verts_of_mem h ye) yz)⟩⟩
  have low := sparse_count (cl.1.mono (aj.trans sub)) (sparse_subset cl.2.1 (aj.trans sub)) an
  have high := sparse_count (cl.1.mono (bj.trans sub)) (sparse_subset cl.2.1 (bj.trans sub)) bn
  have cap : verts A ∩ verts B ⊆ {z} := by
    intro p hp
    apply mem_singleton.mpr
    by_contra ne
    exact bv _ (mem_inter.mp hp).2 ne (av _ (mem_inter.mp hp).1 ne)
  have := (card_le_card cap).trans (card_singleton _).le
  have n : B.card + A.card = J.card := card_sdiff_add_card_eq_card aj
  have := card_union_add_card_inter (verts A) (verts B)
  have := card_le_card (union_subset (verts_mono aj) (verts_mono bj))
  omega

theorem bridge_class (cl : ClassQ G) (xz : z ∈ L) (fresh : x ∉ verts G)
    (mono : ∀ e ∈ G, ∀ t ∈ e, ∀ u ∈ e, (t ∈ L ↔ u ∈ L))
    (zt : z ∈ T) (yt : y ∈ T) (yr : y ∉ L)
    (ht : T.card = 3) (lin : ∀ e ∈ G, (e ∩ T).card ≤ 1) :
    ClassQ (insert T G) := by
  apply mix_class cl ht lin _ zt yt (fun eq => yr (eq ▸ xz))
  · intro e he ze f hf yf
    have dis : Disjoint e f := disjoint_left.mpr fun p pe pf =>
      yr ((mono f hf _ pf _ yf).mp ((mono e he _ ze _ pe).mp xz))
    refine ⟨dis,?_⟩
    intro j hj ej fj
    obtain ⟨p,pe,pj⟩ := not_disjoint_iff.mp ej
    obtain ⟨q,qf,qj⟩ := not_disjoint_iff.mp fj
    exact (yr ((mono _ hf _ qf _ yf).mp ((mono _ hj _ pj _ qj).mp
      ((mono _ he _ ze _ pe).mp xz)))).elim
  intro J sub h
  have en : ∀ t ∈ verts J, t ≠ x := fun _ ht eq => fresh (eq ▸ verts_mono sub ht)
  exact side_gap cl sub (fun _ he _ te _ _ ue _ => mono _ (sub he) _ te _ ue)
    (h zt) xz (en _ (h zt)) (h yt) yr (en _ (h yt))
end JSP621.Score.Five
