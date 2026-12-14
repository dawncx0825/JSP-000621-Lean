module
public import JSP621.FiveSeparate
public import JSP621.FiveFailure
public import JSP621.RimRank

/-! Two-column tests for the six exterior pairs. The coordinates here are
the original labels of the five edges, before passage to cyclic order. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Exterior FiveFrame
variable {α : Type*} [DecidableEq α] {B N A H : System α} {g : ℕ → α}
  {p : ℕ → Finset α} {σ : ℕ → ℕ} {i j : ℕ}

def lines (B : System α) (p : ℕ → Finset α) (I : Finset ℕ) : ℤ :=
  rank B (I.biUnion p)

def testColumns (B : System α) (p : ℕ → Finset α) (a b c d : ℕ) :=
  Meet B (p a) (p d) ∨ lines B p {a,b,c} ≤ 2 ∨ lines B p {b,c,d} ≤ 2 ∨
  lines B p {a,b,c,d} ≤ 3 ∨ gridPairs (p a) (p b) (p c) (p d)

structure Board (B : System α) (p : ℕ → Finset α) : Prop where
  base : 0 ≤ rank B ∅
  unit : ∀ i ∈ rim, rank B (p i) = 2
  diff : Set.InjOn p ↑rim
  lower : ∀ I ⊆ rim, (I.card : ℤ) - 1 ≤ lines B p I
  test : ∀ σ, Label five five σ → rim.image σ = rim →
    testColumns B p (σ 0) (σ 1) (σ 2) (σ 3)

theorem FiveHost.board (h : FiveHost H N A) (a : FiveFrame N A g)
    (eq : doubles N A g = ∅) : Board (del N (verts A)) (offPair N A g) := by
  have sing : ∀ i ∈ Obstruction.rim, {i} ∈ groups N A g := by
    intro i hi
    rw [a.groups_eq,eq]
    simpa [complete] using mem_image_of_mem (fun j : ℕ => ({j} : Finset ℕ)) hi
  have cl := a.exterior_class
  have base : 0 ≤ rank (del N (verts A)) ∅ := by
    obtain ⟨J,hj,h⟩ := rank_attained (del N (verts A)) ∅
    rw [h,Exterior.weight,union_empty]
    rcases J.eq_empty_or_nonempty with rfl|ne
    · simp [support]
    have low := sparse_count (cl.1.mono hj) (cl.sub hj).2.1 ne
    change J.card + 2 ≤ (support J).card at low
    omega
  refine ⟨base,fun i hi => rank_pair cl.1 cl.2.1 (a.single (sing i hi)).1,
    fun i hi j hj e => Classical.byContradiction fun ne => a.distinct (sing i hi) (sing j hj) ne e,
    fun I sub => a.rank_lower h.gap fun i hi => sing i (sub hi),?_⟩
  intro σ lab perm
  have b := a.relabel lab perm
  have zero := image_eq_empty.mp ((doubles_map N A g lab perm).trans eq)
  have f := b.failure zero (h.apart b zero) (h.apart12 b zero) (h.bad b)
  simp only [off_comp,image_insert,image_singleton] at f
  rcases f with l|l|l|l|⟨u,v,w,z,e₀,e₃,e₁,e₂⟩|w
  · exact Or.inl (Or.inl l)
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr (Or.inl l))
  · exact Or.inr (Or.inr (Or.inr (Or.inl l)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u,v,w,z,e₀,e₁,e₂,e₃⟩)))
  exact Or.inl (Or.inr w)

namespace Board
local notation "R" => (lines B p)

theorem submod (B : System α) (p : ℕ → Finset α)
    (X Y U I : Finset ℕ) (hu : U ⊆ X ∪ Y) (hi : I ⊆ X ∩ Y) :
    lines B p U + lines B p I ≤ lines B p X + lines B p Y := by
  have hl : U.biUnion p ⊆ X.biUnion p ∪ Y.biUnion p := by
    rw [← union_biUnion]
    exact biUnion_subset_biUnion_of_subset_left p hu
  have hr : I.biUnion p ⊆ X.biUnion p ∩ Y.biUnion p :=
    subset_inter (biUnion_subset_biUnion_of_subset_left p (Subset.trans hi inter_subset_left))
      (biUnion_subset_biUnion_of_subset_left p (Subset.trans hi inter_subset_right))
  exact (add_le_add (rank_mono B hl) (rank_mono B hr)).trans (rank_submod B _ _)

theorem mono (B : System α) (p : ℕ → Finset α) {I J : Finset ℕ} (s : I ⊆ J) :
    lines B p I ≤ lines B p J := rank_mono B (biUnion_subset_biUnion_of_subset_left _ s)

theorem image (B : System α) (p : ℕ → Finset α) (σ : ℕ → ℕ) (I : Finset ℕ) :
    lines B (p ∘ σ) I = lines B p (I.image σ) := by
  unfold lines
  congr 1
  ext x
  simp [Function.comp_apply]

theorem pair (B : System α) (p : ℕ → Finset α) (i j : ℕ) :
    lines B p {i,j} = rank B (p i ∪ p j) := by simp [lines]

theorem grid {a b c d : ℕ} (w : gridPairs (p a) (p b) (p c) (p d)) (B : System α) :
    lines B p {a,b,c,d} ≤ 4 ∧ lines B p {a,b,c,d} ≤ lines B p {a,b} + 1 ∧
    lines B p {a,b,c,d} ≤ lines B p {c,d} + 1 := by
  simpa [lines,union_assoc] using w.bound B

variable (q : Board B p)
include q

theorem relabel (lab : Label five five σ) (perm : rim.image σ = rim) :
    Board B (p ∘ σ) := by
  have inj : Set.InjOn σ ↑rim := lab.inj.mono
    (coe_subset.mpr (show rim ⊆ verts five by decide))
  have im : ∀ i ∈ rim, σ i ∈ rim := fun i hi => perm ▸ mem_image_of_mem _ hi
  refine ⟨q.base,fun i hi => q.unit _ (im _ hi),fun i hi j hj e =>
    inj hi hj (q.diff (im i hi) (im j hj) e),?_,?_⟩
  · intro I s
    rw [image,←card_image_of_injOn (inj.mono (coe_subset.mpr s))]
    exact q.lower _ ((image_mono σ s).trans perm.subset)
  intro τ l e
  have l' := q.test _ (l.comp lab) (by rw [←image_image,e,perm])
  simpa only [testColumns,Function.comp_apply,image,Finset.image_insert,image_singleton] using l'

theorem one (hi : i ∈ rim) : R {i} = 2 := by simpa [lines] using q.unit i hi

theorem total : 5 ≤ R rim := by
  have l := q.lower rim (Subset.refl _)
  rwa [show rim.card = 6 by decide] at l

theorem entry : testColumns B p 0 1 2 3 := q.test (rotate 0) (rotation (by decide)) (by decide)

theorem high (m34 : Meet B (p 3) (p 4)) (m14 : Meet B (p 1) (p 4))
    (m05 : Meet B (p 0) (p 5)) (m25 : Meet B (p 2) (p 5)) :
    5 ≤ R {0,1,2,3} := by
  let I : Finset ℕ := {0,1,2,3}
  have pre : ∀ i ∈ I, p i ⊆ I.biUnion p := fun i hi => subset_biUnion_of_mem p hi
  have h4 := m34.generate m14 (fun e => absurd
    (q.diff (by decide : 3 ∈ rim) (by decide : 1 ∈ rim) e) (by decide))
    (q.unit _ (by decide)) (q.unit _ (by decide)) (pre 3 (by decide)) (pre 1 (by decide))
  have h5 := m05.generate m25 (fun e => absurd
    (q.diff (by decide : 0 ∈ rim) (by decide : 2 ∈ rim) e) (by decide))
    (q.unit _ (by decide)) (q.unit _ (by decide)) ((pre 0 (by decide)).trans subset_union_left)
    ((pre 2 (by decide)).trans (subset_union_left (s₂:=p 4)))
  have t := q.total
  rw [lines,show rim = insert 5 (insert 4 I) by decide,biUnion_insert,biUnion_insert,
    union_comm (p 4),union_comm (p 5),h5,h4] at t
  exact t

end Board
end JSP621.Score
