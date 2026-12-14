module
public import JSP621.SharpDegree
public import JSP621.LeafClass
public import JSP621.ScoredFailure

/-! Minimization allowing ordinary replacements. The weak bound is
available at the first numerical obstruction itself and at every
smaller system of class Q. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O C : System α}

theorem ClassRestriction (s : C ⊆ O) : Core unitCost O C ↔ Core unitCost C C := by
  have hf : ∀ P, Family O C P ↔ Family C C P := by
    intro P
    exact ⟨fun h => ⟨fun a ha => ⟨(h.1 a ha).2.1,(h.1 a ha).2⟩,h.2⟩,
      fun h => ⟨fun a ha => ⟨(h.1 a ha).2.1.trans s,(h.1 a ha).2⟩,h.2⟩⟩
  simp only [Core,Maximizing,hf]

theorem size_sub (s : C ⊆ O) : size C ≤ size O :=
  Nat.add_le_add (card_le_card (verts_mono s)) (card_le_card s)

theorem size_strict (s : C ⊂ O) : size C < size O :=
  Nat.add_lt_add_of_le_of_lt (card_le_card (verts_mono s.1)) (card_lt_card s)

structure FirstQ (H : System α) : Prop where
  cl : ClassQ H
  cr : Critical H
  co : Connected H
  fail : ¬ Core unitCost H H
  smaller : ∀ M : System α, ClassQ M → size M < size H → ∀ C ⊆ M,
    Critical C → Connected C → Core unitCost M C
  weak : ∀ M : System α, ClassQ M → size M ≤ size H → 9 * tau M ≤ 4 * (verts M).card

theorem firstQ_of_failure (neg : ¬ Erdos757.Target) : ∃ H : System ℝ, FirstQ H := by
  classical
  obtain ⟨J,hj⟩ := leastQ_of_failure neg
  obtain ⟨K,sub,bad,mini,r,c⟩ := least_weak hj.1.1 hj.2.1
  obtain ⟨D,sd,cr,co,fail,_⟩ := proper_first (hj.1.1.mono sub)
    (sparse_subset hj.1.2.1 sub) c r bad mini
  have ex : ∃ n : ℕ, ∃ H : System ℝ, size H = n ∧ ClassQ H ∧ Critical H ∧
      Connected H ∧ ¬ Core unitCost H H :=
    ⟨_,D,rfl,hj.1.sub (sd.1.trans sub),cr,co,fun h => fail ((ClassRestriction sd.1).mpr h)⟩
  obtain ⟨H,eq,hcl,hcr,hco,hf⟩ := Nat.find_spec ex
  have small : size H ≤ size D := by
    rw [eq]
    exact Nat.find_min' ex ⟨D,rfl,hj.1.sub (sd.1.trans sub),cr,co,
      fun h => fail ((ClassRestriction sd.1).mpr h)⟩
  refine ⟨H,hcl,hcr,hco,hf,?_,?_⟩
  · intro M hm lt C sc cr' co'
    apply (ClassRestriction sc).mpr
    have hl := (size_sub sc).trans_lt lt
    rw [eq] at hl
    by_contra n
    exact Nat.find_min ex hl ⟨C,rfl,hm.sub sc,cr',co',n⟩
  intro M hm le
  exact hj.2.2 M hm (((le.trans small).trans_lt (size_strict sd)).trans_le (size_sub sub))

theorem FirstQ.ih (h : FirstQ H) (C : System α) (s : C ⊂ H)
    (r : Critical C) (c : Connected C) : Core unitCost H C :=
  (ClassRestriction s.1).mpr (h.smaller C (h.cl.sub s.1) (size_strict s) C (Subset.refl _) r c)

theorem FirstQ.step (h : FirstQ H) {P : Finset (Occ α)} (hp : Maximizing H H P) :
    Step H H P := ⟨h.cl.1,h.co,h.cr,h.ih,hp⟩

def Blank (H : System α) : Prop := ∀ Q, Family H H Q → amount H Q = 0

theorem Blank.low {a : Occ α} (z : Blank H) (ha : Valid H H a) :
    2 ≤ (positions (H \ a.1) a.2).card := by
  have h : Family H H {a} := ⟨by simpa,by simp⟩
  have hz := z _ h
  simp only [amount,total,sum_singleton,score] at hz
  omega

theorem FirstQ.cases (h : FirstQ H) :
    (Blank H ∧ 2 ≤ value unitCost H ∧ value unitCost H ≤ 4 ∧
      (value unitCost H = 2 → ¬ Compatible H) ∧
      (3 ≤ value unitCost H → Compatible H ∧ ∀ x ∈ verts H, 2 ≤ deg H x)) ∨
    (∃ P, Maximizing H H P ∧ (gap H P = 2 ∨ gap H P = 3) ∧
      ∃ a ∈ P, score H a.1 a.2 = 1) := by
  have n := h.fail
  unfold Core at n
  push Not at n
  obtain ⟨P,hp,no⟩ := n
  have st := h.step hp
  rcases P.eq_empty_or_nonempty with empty|ne
  · left
    have hz : amount H P = 0 := by simp [empty,amount,total]
    have bl : Blank H := fun Q hq => Nat.eq_zero_of_le_zero ((hp.2.2 Q hq).trans hz.le)
    have hupper := st.upper h.cl.2.1
    have hlow : 2 ≤ value unitCost H := by
      have := gap_of_no_score h.fail bl P hp.1
      omega
    have eq : gap H P = 2 * value unitCost H := by simp [gap,excess,hz]
    refine ⟨bl,hlow,by omega,?_,fun hi => ⟨st.compatible (by omega),st.no_leaf (by omega)⟩⟩
    intro he hc
    apply h.fail
    intro Q hq
    rw [bl Q hq.1]
    exact ⟨Or.inr ⟨he,rfl,hc⟩,by simp [excess,he]⟩
  right
  have upper := scored_bound unitCost (fun _ _ => le_rfl) h.co h.cl.1.edges_nonempty
    h.cr (fun e he => (h.cl.1.1.card3 _ he).le) h.ih hp ne
  by_cases he : excess (value unitCost H) (amount H P) = 3
  · exact ⟨P,hp,Or.inr he,scored_tie_defective hp he⟩
  have hn : ¬ (excess (value unitCost H) (amount H P) = 2 →
      ∀ a ∈ P, score H a.1 a.2 = 2) :=
    fun hh => by
      obtain ⟨he,a,ha,nh⟩ := no (Or.inl (by omega))
      exact nh (hh he a ha)
  push Not at hn
  obtain ⟨eq,a,ha,nh⟩ := hn
  have pos := hp.2.1 a ha
  have ub : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  exact ⟨P,hp,Or.inl eq,a,ha,by omega⟩

end JSP621.Score
