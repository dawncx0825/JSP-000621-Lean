module
public import JSP621.FiveRejoin
public import JSP621.FiveBad

/-! Opposite arms are disjoint in the six separate-arm case of §11.
Reflecting the columns sends the original pair 1,4 to 0,3. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}
  {w u v : α} {e f : Finset α}

namespace Five
private def turn (i : ℕ) := if i < 2 then 1 - i else if i = 6 then 6 else 7 - i

private theorem turn_label : Label five five turn := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, turn i = turn j → i = j := by decide
  refine ⟨?_,by decide⟩
  rw [show verts five = seven by decide]
  exact fun _ hi _ hj => inj _ hi _ hj

theorem overlap_model (a : FiveFrame N A g) (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (rob : Robust (del N {g 0})) (val : value unitCost N = 3)
    (single : doubles N A g = ∅) :
    ∃ k, FiveFrame N A k ∧ doubles N A k = ∅ ∧ ClassQ (model N A k) := by
  obtain ⟨L,d⟩ := separated a first sz hw hu hf hl rob val single
  have perm : rim.image turn = rim := by decide
  refine ⟨g ∘ turn,a.relabel turn_label perm,?_,d.rejoin a hw hf⟩
  have eq := doubles_map N A g turn_label perm
  rw [single] at eq
  exact image_eq_empty.mp eq
end Five

theorem FiveHost.disjoint_arms (h : FiveHost H N A) (a : FiveFrame N A g)
    (single : doubles N A g = ∅) (he : e ∈ N \ A) (hf : f ∈ N \ A)
    (ze : g 0 ∈ e) (tf : g 3 ∈ f) : Disjoint e f := by
  apply disjoint_left.mpr
  intro w we wf
  have za : g 0 ∈ verts A := a.label.vertex (by decide)
  have ta : g 3 ∈ verts A := a.label.vertex (by decide)
  have ext : ∀ r ∈ N \ A, ∀ t ∈ r, t ∈ verts A → ∀ p ∈ r, p ∈ verts A → t = p :=
    fun _ hr _ tr tx _ pr px => card_le_one.mp (Five.single_contact a single hr)
      _ (mem_inter.mpr ⟨tr,tx⟩) _ (mem_inter.mpr ⟨pr,px⟩)
  have out : w ∉ verts A := fun wa =>
    Five.pair_ne a (i:=0) (j:=3) (by decide) (by decide) (by decide)
      ((ext _ he _ ze za _ we wa).trans (ext _ hf _ wf wa _ tf ta))
  have form : ∀ r ∈ N \ A, ∀ t ∈ r, t ∈ verts A → w ∈ r →
      ∃ p ∉ verts A, {t,w,p} = r := by
    intro r hr t tr tx wr
    have wt : w ≠ t := fun eq => out (eq.symm ▸ tx)
    have we' := mem_erase.mpr ⟨wt,wr⟩
    have n : ((r.erase t).erase w).card = 1 := by
      rw [card_erase_of_mem we',card_erase_of_mem tr,a.lin.card3 _ (mem_sdiff.mp hr).1]
    obtain ⟨p,eq⟩ := card_eq_one.mp n
    have pe := mem_of_mem_erase (show p ∈ (r.erase t).erase w by rw [eq];simp)
    have pr := mem_of_mem_erase pe
    refine ⟨p,fun px => (mem_erase.mp pe).1 (ext _ hr _ pr px _ tr tx),?_⟩
    rw [← eq,insert_erase we',insert_erase tr]
  obtain ⟨u,hu,eq⟩ := form _ he _ ze za we
  obtain ⟨v,_,eq'⟩ := form _ hf _ tf ta wf
  obtain ⟨k,b,_,cl⟩ := Five.overlap_model a h.first h.sz out hu (eq.symm ▸ he)
    (eq'.symm ▸ hf) (h.rim _ a _ (by decide)) h.val single
  exact h.bad b cl
end JSP621.Score
