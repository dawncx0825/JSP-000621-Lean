module
public import JSP621.TripleSide

/-! Summation for at most three surviving demands. A single marked
piece is charged directly. With several marked pieces, at most one
can contain the distinguished demand. -/
@[expose] public section
namespace JSP621.Score.TripleData
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G L C : System α} {P : Finset (Occ α)}
  {W f : Finset α} {s k d : ℕ}

def tax (G : System α) (f : Finset α) (d : ℕ) (C : System α) :=
  2 * (C \ G).card + (if f ∈ C \ G then (6 - 2*d : ℕ)
    else if (C \ G).card = 1 then 2 else 4 : ℕ)

variable (m : TripleData H G L P W s k d f)
include m

private theorem marks_bound :
    (marked G L).Nonempty ∧
    ((marked G L).card = 1 → (∑ C ∈ marked G L, tax G f d C) ≤
      2 * (L \ G).card + (if f ∈ L \ G then 6 - 2*d else 4)) ∧
    (∑ C ∈ marked G L, tax G f d C) ≤
      4 * (L \ G).card + (if f ∈ L \ G then 4 - 2*d else 0) := by
  have sub : marked G L ⊆ comps L := sdiff_subset
  have all : (marked G L).biUnion (fun C => C \ G) = L \ G := by
    ext e
    constructor
    · intro h
      obtain ⟨C,hc,he⟩ := mem_biUnion.mp h
      exact sdiff_subset_sdiff (isClosedIn_of_mem_comps (sub hc)).1 (Subset.refl _) he
    intro h
    obtain ⟨el,ng⟩ := mem_sdiff.mp h
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp (show e ∈ (comps L).biUnion id by
      rw [biUnion_comps m.hn];exact el)
    exact mem_biUnion.mpr ⟨C,(mark_iff hc).mpr (fun cg => ng (cg ec)),mem_sdiff.mpr ⟨ec,ng⟩⟩
  have ne : (marked G L).Nonempty := by
    obtain ⟨e,he⟩ := m.marks
    rw [← all] at he
    obtain ⟨C,hc,_⟩ := mem_biUnion.mp he
    exact ⟨C,hc⟩
  refine ⟨ne,?_,?_⟩
  · intro one
    obtain ⟨C,eq⟩ := card_eq_one.mp one
    rw [eq,singleton_biUnion] at all
    rw [eq,sum_singleton,tax,all]
    split_ifs <;> omega
  have dis : (marked G L : Set (System α)).PairwiseDisjoint (fun C => C \ G) :=
    fun _ hc _ hd ne => (disjoint_of_comps m.hn (sub hc) (sub hd) ne).mono
      sdiff_subset sdiff_subset
  have n := congrArg Finset.card all
  rw [card_biUnion dis] at n
  let A := (marked G L).filter fun C => f ∈ C \ G
  have atMost : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro C hc D hd
    obtain ⟨hc,fc⟩ := mem_filter.mp hc
    obtain ⟨hd,fd⟩ := mem_filter.mp hd
    by_contra ne
    exact disjoint_left.mp (dis hc hd ne) fc fd
  have sum : (∑ C ∈ marked G L, tax G f d C) ≤ ∑ C ∈ marked G L,
      (4 * (C \ G).card + if f ∈ C \ G then 4 - 2*d else 0) := by
    apply sum_le_sum
    intro C hc
    have := (sdiff_nonempty.mpr ((mark_iff (sub hc)).mp hc)).card_pos
    have := m.short
    unfold tax
    split_ifs <;> omega
  rw [sum_add_distrib,← mul_sum,n,← sum_filter,sum_const,smul_eq_mul] at sum
  apply sum.trans
  apply Nat.add_le_add_left
  by_cases fm : f ∈ L \ G
  · rw [ite_eq_left fm]
    exact (Nat.mul_le_mul_right _ atMost).trans (by simp)
  have empty : A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro C hc
    obtain ⟨hc,fc⟩ := mem_filter.mp hc
    exact fm (all ▸ mem_biUnion.mpr ⟨C,hc,fc⟩)
  rw [ite_eq_right fm]
  change A.card * _ ≤ _
  rw [empty,card_empty,zero_mul]

private theorem aggregate_bound (c : System α → ℕ)
    (slots : ∀ C ∈ side G L, Slots H C (c C)) :
    (∑ C ∈ marked G L, tax G f d C) + (∑ C ∈ side G L, c C) + d ≤
      12 + (k - (L \ G).card) + (G \ L).card + (side G L).card := by
  obtain ⟨ne,single,multi⟩ := m.marks_bound
  obtain ⟨nil,strict,sharp⟩ := m.side_bound c slots
  have := m.min
  have := m.le
  have := m.budget
  have := m.max
  have := m.short
  have := ne.card_pos
  have := m.marks.card_pos
  have sideCases : ((side G L).card = 0 ∧ (∑ C ∈ side G L, c C) = 0) ∨
      (1 ≤ (side G L).card ∧
      (∑ C ∈ side G L, c C) < s + 3 * (k - (L \ G).card) + d + (G \ L).card) := by
    rcases (side G L).eq_empty_or_nonempty with e|e
    · exact Or.inl ⟨card_eq_zero.mpr e,nil e⟩
    exact Or.inr ⟨e.card_pos,strict e⟩
  by_cases fm : f ∈ L \ G
  · have := m.extra fm
    rw [ite_eq_left fm] at single multi
    omega
  have := mt m.paid fm
  rw [ite_eq_right fm] at single multi
  omega

private theorem piece (hc : C ∈ comps L) :
    ∃ Q, ∃ c : ℕ, Family H C Q ∧ (C ∈ side G L → Slots H C c) ∧
      2 * value unitCost C + ((if C ∈ side G L then 1 else 0 : ℕ) : ℤ) ≤
        (amount H Q : ℤ) + toll H G L C + (if C ∈ side G L then c else 0 : ℕ) +
        (if C ∈ marked G L then tax G f d C else 0 : ℕ) := by
  by_cases cg : C ⊆ G
  · have sideC : C ∈ side G L := mem_filter.mpr ⟨hc,cg⟩
    have no : C ∉ marked G L := fun h => (mark_iff hc).mp h cg
    have ch : C ⊂ H := lt_of_le_of_lt cg m.gh
    have ck := m.cr.component m.hn hc
    have co := component_connected m.hn hc
    obtain ⟨Q,hq,pairs⟩ := m.st.pairs C ch ck co
    obtain ⟨c,slot,b⟩ := twin_piece unitCost (fun _ _ => le_rfl) m.st.co
      m.st.ha.edges_nonempty m.st.cr (fun _ he => (m.st.ha.1.card3 _ he).le) m.st.ih
      ch ck co hq pairs
    refine ⟨Q,c,hq.1,fun _ => slot,?_⟩
    rw [ite_eq_left sideC,ite_eq_left sideC,ite_eq_right no]
    have := side_pos (H := H) hc cg
    omega
  have markC := (mark_iff hc).mpr cg
  have no : C ∉ side G L := (mem_sdiff.mp markC).2
  obtain ⟨Q,hq,v⟩ := m.special C hc cg
  refine ⟨Q,0,hq,fun h => (no h).elim,?_⟩
  rw [ite_eq_right no,ite_eq_right no,ite_eq_left markC,tax]
  omega

private theorem restore (R : System α → Finset (Occ α)) (fam : ∀ C ∈ comps L, Family H C (R C)) :
    (∑ C ∈ comps L, amount H (R C)) + s ≤ amount H P := by
  have dis : (comps L : Set (System α)).PairwiseDisjoint R := by
    intro C hc D hd ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx⟩ := ((fam C hc).1 a ha).nonempty
    exact disjoint_left.mp (disjoint_verts_of_comps hc hd ne)
      (((fam C hc).1 a ha).support hx) (((fam D hd).1 a hb).support hx)
  have union := (join_families (Subset.refl L) fam).1
  have lifted : Family H H ((comps L).biUnion R) := by
    refine ⟨?_,union.2⟩
    intro a ha
    obtain ⟨v,_,h⟩ := union.1 a ha
    exact ⟨v,v,h⟩
  have hi := m.rescore _ lifted fun a ha => m.away.mono_right (union.1 a ha).support
  unfold amount total at hi ⊢
  rw [sum_biUnion dis] at hi
  exact hi

theorem impossible : False := by
  choose! R c data using fun C (hc : C ∈ comps L) => m.piece hc
  have bound := m.aggregate_bound c (fun C hc => (data _ (mem_filter.mp hc).1).2.1 hc)
  have pay := m.restore R (fun C hc => (data _ hc).1)
  have sm := sum_le_sum (s := comps L) (fun C hc => (data _ hc).2.2)
  have ss : side G L ⊆ comps L := filter_subset _ _
  have ms : marked G L ⊆ comps L := sdiff_subset
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost m.hn,← Nat.cast_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ss,inter_eq_right.mpr ms,
    sum_const,smul_eq_mul,mul_one] at sm
  change 2 * value unitCost L + ((side G L).card : ℤ) ≤
    ((∑ C ∈ comps L, amount H (R C)) : ℕ) + (((∑ C ∈ comps L, toll H G L C) : ℕ) : ℤ) +
    ((∑ C ∈ side G L, c C) : ℕ) + ((∑ C ∈ marked G L, tax G f d C) : ℕ) at sm
  have := m.bill
  have := m.value_gain
  have eq := m.eq
  unfold gap excess at eq
  omega

end JSP621.Score.TripleData
