module
public import JSP621.TriangleLift

/-! Numerical induction after subdivision. The empty family is
intentional in the compatible value-two exception. -/
@[expose] public section
namespace JSP621.Triangle
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {L G M : System α}
  {T : Finset α}

theorem bound (first : FirstQ M) (hg : Function.Injective g)
    (hd : Disjoint (row g) (verts L)) (he : tip g ∈ L) (ha : InA L) (co : Connected L)
    (cr : Critical L) (hc : ClassQ (L.erase (tip g)))
    (notall : ∀ S, IsTauSet L S → ¬ tip g ⊆ S)
    (small : size L + 5 < size M) (sub : L ⊆ insert T G)
    (no : ∀ d, Valid L L d → score L d.1 d.2 = 2 → T ∉ d.1) :
    ∃ Q, Family G L Q ∧ (gap L Q ≤ 4 ∨ gap L Q ≤ 6 ∧ Q = ∅) := by
  let D := swap L g
  have cl : ClassQ D := closed hg (hd.mono_right (verts_mono (erase_subset _ _))) hc
  have cc := critical hg hd he ha.edges_nonempty cr notall
  have ht := exact_cost hg hd he ha.edges_nonempty notall
  have ⟨sizeD,vD⟩ := counts hg hd he ht
  have sm : size D < size M := sizeD.trans_lt small
  obtain ⟨P,hp⟩ := exists_maximizing D D
  have ⟨lo,tie⟩ := first.smaller D cl sm D (Subset.refl _) cc (connected co he) P hp
  change value unitCost D = value unitCost L - 1 at vD
  rcases lo with lo|exc
  · let Q := P.filter (fun b => T ∉ b.1)
    have qp : Q ⊆ P := filter_subset _ _
    have lift := fun b (hb : b ∈ P) => same_score hg hd he hc (hp.1.1 _ hb)
    have fam : Family G L Q := by
      refine ⟨fun b hb => ⟨?_,(lift _ (qp hb)).1.2⟩,hp.1.2.subset (coe_subset.mpr qp)⟩
      intro e eb
      exact (mem_insert.mp (sub ((lift _ (qp hb)).1.1 eb))).resolve_left
        (fun eq => (mem_filter.mp hb).2 (eq ▸ eb))
    have amt : amount D Q = amount L Q := sum_congr rfl fun b hb => (lift _ (qp hb)).2
    refine ⟨Q,fam,Or.inl ?_⟩
    have total' : amount D (P \ Q) + amount D Q = amount D P := sum_sdiff qp
    have useT : ∀ b ∈ P \ Q, T ∈ b.1 := by
      intro b hb
      obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
      exact Classical.byContradiction fun n => nb (mem_filter.mpr ⟨hb,n⟩)
    have cnt : (P \ Q).card ≤ 1 := by
      apply card_le_one.mpr
      intro a hA b hB
      by_contra n
      have ap := (mem_sdiff.mp hA).1
      have bp := (mem_sdiff.mp hB).1
      exact disjoint_left.mp ((lift _ ap).1.disjoint_base (lift _ bp).1 (hp.1.2 ap bp n)
        (fun _ h => (ha.1.card3 _ h).le)) (useT a hA) (useT b hB)
    have notfull : ∀ b ∈ P \ Q, score D b.1 b.2 ≠ 2 := by
      intro b hb eq
      obtain ⟨vb,sc⟩ := lift b (mem_sdiff.mp hb).1
      exact no b vb (sc.symm.trans eq) (useT b hb)
    have le : amount D (P \ Q) ≤ 1 := by
      have h : ∑ b ∈ P \ Q, score D b.1 b.2 ≤ ∑ _b ∈ P \ Q, 1 := by
        apply sum_le_sum
        intro b hb
        have := notfull b hb
        have : score D b.1 b.2 ≤ 2 := Nat.sub_le _ _
        omega
      rw [sum_const,smul_eq_mul,mul_one] at h
      exact h.trans cnt
    by_cases eq : excess (value unitCost D) (amount D P) = 2
    · have emp : P \ Q = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb =>
        notfull b hb (tie eq _ (mem_sdiff.mp hb).1)
      have zero : amount D (P \ Q) = 0 := by simp [emp,amount,total]
      unfold gap excess at *
      omega
    unfold gap excess at *
    omega
  refine ⟨∅,⟨by simp,by simp⟩,Or.inr ⟨?_,rfl⟩⟩
  have := exc.1
  simp only [gap,excess,amount,total,sum_empty]
  omega

end JSP621.Triangle
