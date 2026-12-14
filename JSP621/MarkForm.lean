module
public import JSP621.Joint

/-! Triples marked for expansion carry distinct pairs not already
covered by an ordinary edge. No linearity assumption concerns a mark. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {K O M G : System α}

def Reserved (M O : System α) (J : Finset α → Finset α) : Prop :=
  Set.InjOn J ↑M ∧ ∀ e ∈ M, J e ⊆ e ∧ (J e).card = 2 ∧ ∀ f ∈ O, ¬J e ⊆ f

structure Markable (K O : System α) : Prop where
  sub : O ⊆ K
  cl : ClassQ O
  cr : Critical K
  co : Connected K
  triples : ∀ e ∈ K, e.card = 3
  few : (K \ O).card ≤ 3
  reserve : ∃ J, Reserved (K \ O) O J

def MarkedBound (K O : System α) : Prop :=
  ∃ Q, Family O K Q ∧ (∀ a ∈ Q, 0 < score K a.1 a.2) ∧
    (gap K Q ≤ 3 * (K \ O).card + 1 ∨
     gap K Q ≤ 2 * (K \ O).card + 2 ∧ (∀ a ∈ Q, score K a.1 a.2 = 2) ∨
     gap K Q ≤ 2 * (K \ O).card + 4 ∧ Q = ∅)

theorem ordinary_bound (h : FirstQ M) (d : Markable K O) (sm : size K < size M)
    (zero : (K \ O).card = 0) : MarkedBound K O := by
  have eq : K = O := Subset.antisymm
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)) d.sub
  subst O
  obtain ⟨Q,hq⟩ := exists_maximizing K K
  obtain ⟨bound,tie⟩ := h.smaller K d.cl sm K (Subset.refl _) d.cr d.co Q hq
  refine ⟨Q,hq.1,hq.2.1,?_⟩
  rw [zero]
  unfold gap
  rcases bound with bound | ⟨v,q,_⟩
  · by_cases t : excess (value unitCost K) (amount K Q) = 2
    · exact Or.inr (Or.inl ⟨by omega,tie t⟩)
    exact Or.inl (by omega)
  right;right
  refine ⟨by unfold excess; omega,?_⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  have pos : 0 < amount K Q := sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,ha,hq.2.1 _ ha⟩
  omega

/-- Transfer a numerical certificate across one expansion. A new
defective block costs one. If the new block is intact it accounts for
the entire packing and the expansion was the final one. -/
theorem MarkedBound.restore {L U : System α} (h : MarkedBound L U)
    (step : (K \ O).card = (L \ U).card + 1)
    (val : value unitCost L = value unitCost K - 1)
    (good : Occ α → Prop) [DecidablePred good]
    (kept : ∀ a, Valid U L a → good a →
      Valid O K a ∧ score L a.1 a.2 ≤ score K a.1 a.2)
    (unique : ∀ a, Valid U L a → 0 < score L a.1 a.2 → ¬good a →
      ∀ b, Valid U L b → 0 < score L b.1 b.2 → ¬good b → ¬ Disjoint a.2 b.2)
    (full : ∀ a, Valid U L a → score L a.1 a.2 = 2 → ¬good a →
      (L \ U).card = 0 ∧ ∀ b, Valid U L b → ¬ Disjoint a.2 b.2) :
    MarkedBound K O := by
  obtain ⟨Q,hq,pos,cases⟩ := h
  let P := Q.filter good
  have sub : P ⊆ Q := filter_subset _ _
  have pf : Family O K P := ⟨fun _ ha => (kept _ (hq.1 _ (sub ha)) (mem_filter.mp ha).2).1,
    fun _ ha _ hb ne => hq.2 (sub ha) (sub hb) ne⟩
  have ps : ∀ a ∈ P, score L a.1 a.2 ≤ score K a.1 a.2 :=
    fun _ ha => (kept _ (hq.1 _ (sub ha)) (mem_filter.mp ha).2).2
  have sum : amount L P ≤ amount K P := sum_le_sum ps
  refine ⟨P,pf,fun a ha => (pos _ (sub ha)).trans_le (ps a ha),?_⟩
  by_cases eq : Q ⊆ P
  · have eq' := Subset.antisymm eq sub
    have lo : gap K P ≤ gap L Q + 2 := by
      rw [eq']
      unfold gap excess
      omega
    rcases cases with c | ⟨c,t⟩ | ⟨c,z⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,fun a ha => le_antisymm (Nat.sub_le _ _)
        ((t a (sub ha)).symm.le.trans (ps a ha))⟩)
    exact Or.inr (Or.inr ⟨by omega,eq'.symm.trans z⟩)
  obtain ⟨a,ha,na⟩ := not_subset.mp eq
  have no : ¬good a := fun ga => na (mem_filter.mpr ⟨ha,ga⟩)
  have same : Q = insert a P := by
    refine Subset.antisymm ?_ (insert_subset ha sub)
    intro b hb
    by_cases bg : good b
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hb,bg⟩)
    apply mem_insert.mpr
    left
    by_contra ne
    exact unique a (hq.1 _ ha) (pos _ ha) no b (hq.1 _ hb) (pos _ hb) bg
      (hq.2 ha hb (Ne.symm ne))
  have am : amount L Q = score L a.1 a.2 + amount L P := by
    rw [same];exact sum_insert na
  by_cases two : score L a.1 a.2 = 2
  · obtain ⟨zero,all⟩ := full _ (hq.1 _ ha) two no
    have empty : P = ∅ := eq_empty_of_forall_notMem fun b hb =>
      all _ (hq.1 _ (sub hb)) (hq.2 ha (sub hb) (fun eq => na (eq ▸ hb)))
    refine Or.inr (Or.inr ⟨?_,empty⟩)
    rcases cases with c | ⟨c,_⟩ | ⟨_,z⟩
    · unfold gap excess at c ⊢; omega
    · unfold gap excess at c ⊢; omega
    exact (notMem_empty _ (z ▸ ha)).elim
  have ub : score L a.1 a.2 ≤ 2 := Nat.sub_le _ _
  rcases cases with c | ⟨_,t⟩ | ⟨_,z⟩
  · left;unfold gap excess at c ⊢;omega
  · exact (two (t _ ha)).elim
  exact (notMem_empty _ (z ▸ ha)).elim

end JSP621.Score
