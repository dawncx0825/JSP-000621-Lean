module
public import JSP621.ExpandScore

/-! Finish the three-contact bound for all inserted triples. When the
block avoids the triple, the expanded system has the same size as the
first failure. Transport minimality and use the ordinary two-contact
exclusion there. No induction on a system of equal size is needed. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G : System α}
  {x y t c u v : α} {f l T : Finset α} {b : Occ α}
local notation "M" => expansion G x y t c u v

theorem Centered.first (d : Centered H G x y t c u v) (h : FirstQ H)
    (old : ∀ b, Valid G (insert ({c,u,v} : Finset α) G) b →
      2 ≤ (positions (insert ({c,u,v} : Finset α) G \ b.1) b.2).card)
    (large : 8 ≤ (verts G).card) : FirstQ M ∧ Blank M := by
  obtain ⟨P,hp⟩ := exists_maximizing M M
  have inside : ∀ b ∈ P, c ∈ b.2 := fun b hb => d.scored old (hp.1.1 b hb) (hp.2.1 b hb)
  have card : P.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    by_contra fun ne => disjoint_left.mp (hp.1.2 ha hb ne) (inside a ha) (inside b hb)
  have small : amount M P ≤ ∑ _b ∈ P, 1 := by
    apply sum_le_sum
    intro b hb
    have ne : score M b.1 b.2 ≠ 2 :=
      fun s => absurd (d.intact (hp.1.1 _ hb) (inside _ hb) s) (by omega)
    have le : score M b.1 b.2 ≤ 2 := Nat.sub_le _ _
    omega
  rw [sum_const,smul_eq_mul] at small
  have sizeM := d.same.1
  have val := d.same.2
  have big : 2 < excess (value unitCost M) (amount M P) := by unfold excess; omega
  have bad : ¬ Compatible M := by
    have edge : ({t,x,y} : Finset α) ∈ M := mem_insert_self _ _
    apply leaf_not_compatible edge (show t ∈ ({t,x,y} : Finset α) by simp)
      (d.closed.1.1.card3 _ edge)
    intro e he te
    exact (mem_insert.mp he).resolve_right fun h => d.data.fresh_leaf (mem_verts_of_mem h te)
  have m : FirstQ M := ⟨d.closed,d.critical,d.connected,
    fun core => (core P hp).1.elim (not_le.mpr big) (fun q => bad q.2.2),
    fun A ca sm => h.smaller A ca (sm.trans_eq sizeM),
    fun A ca sm => h.weak A ca (sm.trans_eq sizeM)⟩
  refine ⟨m,?_⟩
  have empty : P = ∅ := by
    by_contra ne
    exact (not_le.mpr big) (scored_two unitCost (fun _ _ => le_rfl) m.co
      m.cl.1.edges_nonempty m.cr (fun _ he => (m.cl.1.1.card3 _ he).le)
      m.ih (m.pairs M m.cl le_rfl) hp (nonempty_iff_ne_empty.mpr ne))
  intro Q hq
  have a := hp.2.2 Q hq
  simp only [empty,amount,total,sum_empty] at a
  exact Nat.eq_zero_of_le_zero a

theorem Centered.avoid (d : Centered H G x y t c u v) (h : FirstQ H)
    (old : ∀ b, Valid G (insert ({c,u,v} : Finset α) G) b →
      2 ≤ (positions (insert ({c,u,v} : Finset α) G \ b.1) b.2).card)
    (vb : Valid G G b) (ds : Disjoint ({c,u,v} : Finset α) b.2) :
    3 ≤ (positions (insert ({c,u,v} : Finset α) G \ b.1) b.2).card := by
  have large : 8 ≤ (verts G).card := by
    have n := vb.six
    have le := card_le_card vb.1
    have a := sparse_count d.base.old.1 d.base.old.2.1 (card_pos.mp (by omega))
    omega
  obtain ⟨m,z⟩ := d.first h old large
  have sub : b.1 ⊆ M := fun e he => by simp [expansion,Leaf.swap,vb.1 he]
  have hi := m.three_contacts z b ⟨sub,sub,vb.2.2⟩
  refine hi.trans (card_le_card ?_)
  intro p hp
  obtain ⟨e,w⟩ := p
  obtain ⟨he,hw⟩ := mem_sigma.mp hp
  obtain ⟨em,ne⟩ := mem_sdiff.mp he
  obtain ⟨we,wb⟩ := mem_inter.mp hw
  have no := disjoint_left.mp d.data.fresh (vb.support wb)
  have nt := disjoint_right.mp ds wb
  refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem ?_,ne⟩,hw⟩
  simp only [expansion,Leaf.swap,mem_insert] at em
  rcases em with rfl|rfl|rfl|eg
  · contradiction
  · simp only [mem_insert,mem_singleton] at no nt we
    grind
  · simp only [mem_insert,mem_singleton] at no nt we
    grind
  exact eg

theorem Terminal.robust_triple (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3) :
    Robust (insert T G) := by
  obtain ⟨q,old⟩ := a.insertion h z eq ts n
  intro b vb
  by_cases ds : Disjoint T b.2
  · have sub : b.1 ⊆ G := by
      intro e he
      rcases mem_insert.mp (vb.1 he) with rfl|eg
      · have two := vb.two_inside he
        rw [disjoint_iff_inter_eq_empty.mp ds,card_empty] at two
        omega
      exact eg
    obtain ⟨c,u,v,cu,cv,uv,rfl⟩ := card_eq_three.mp n
    exact (a.centered h z eq ts cu cv uv).avoid h old ⟨sub,sub,vb.2.2⟩ ds
  apply a.contacts h z eq ts n vb
  apply q.old.sub
  intro e he
  obtain ⟨he,d⟩ := mem_filter.mp he
  exact (mem_insert.mp he).resolve_left fun eq' => ds (eq' ▸ d)

end JSP621.Score
