module
public import JSP621.ColumnClass
public import JSP621.ColumnBill
public import JSP621.CircuitShell

/-! Common data for the three reductions of the upper row. An absent
constraint or an absent shortened edge is represented by the empty set. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn
variable {α : Type*} [DecidableEq α]

structure ColumnEdit (H N A : System α) (g : ℕ → α) (K : System α)
    (X E : Finset α) (i j : ℕ) : Prop where
  col : CleanColumn N A g
  host : FiveHost H N A
  ij : i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4
  ext : X ⊆ ends N A g
  fresh : X ∉ core N A g
  removed : E = ∅ ∨ E ∈ del N (verts A) ∧ X ⊆ E ∧ X.card = 2
  full : X.card = 3 → offPair N A g j ⊆ X
  pair : X.card = 2 → (X ∩ offPair N A g j).Nonempty
  kept : X ∈ K ↔ X ≠ ∅
  sub : K ⊆ insert X ((core N A g).erase E)
  cr : Critical K
  adm : ∀ k ∈ ({0,3} : Finset ℕ), ClassQ (columnOrd K (markedArm N A g k) X)

namespace ColumnEdit
def unpaid (X Y : Finset α) := if X.card = 3 then ∅ else Y

def charge (F : System α) (Q W : Finset α) (x : α) :=
  deg F x + (if x ∈ Q then 1 else 0) + (if x ∈ W then 1 else 0)

end ColumnEdit
end JSP621.Score
end

@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
variable (m : ColumnEdit H N A g K X E i j)
include m

theorem ir : i ∈ rim := by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem jr : j ∈ rim := by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem away : Disjoint (verts A) X :=
  (exterior_disjoint N A).mono_right (m.ext.trans m.col.ends_sub)

theorem old (he : e ∈ K) (no : e ≠ X) : e ∈ G ∧ e ≠ E :=
  ((mem_erase.mp ((mem_insert.mp (m.sub he)).resolve_left no))).symm

theorem no_empty (he : e ∈ K) : e.Nonempty := by
  by_cases eq : e = X
  · subst e
    exact ne_empty_iff_nonempty.mp (m.kept.mp he)
  exact card_pos.mp (by rw [(m.col.linear m.host).card3 _ (m.old he eq).1];decide)

theorem support : verts K ⊆ verts G := by
  intro x hx
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
  by_cases eq : e = X
  · subst e
    rw [m.col.support_core m.host]
    exact mem_union_right _ (m.col.ends_sub (m.ext xe))
  exact mem_verts_of_mem (m.old he eq).1 xe

theorem foldedLin : IsL3 (merged (N \ A) (g 0) (g 3)) :=
  (m.col.diagram m.host).identified.linear (model_old_linear m.col.toFiveFrame)

theorem fold_inj : Set.InjOn (Finset.image (fold g)) ↑(N \ A) :=
  model_inj (model_old_linear m.col.toFiveFrame) m.foldedLin

theorem fold_mem (he : e ∈ J) (ha : e ∉ A) :
    e.image (fold g) ∈ insert (insert (g j) (P j)) T := by
  have hr : e.image (fold g) ∈ merged (N \ A) (g 0) (g 3) :=
    mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_filter.mp he).1,ha⟩)
  have no : e.image (fold g) ≠ insert (g i) (P i) := by
    intro eq
    have h : g i ∈ e.image (fold g) := by rw [eq];simp
    have ne : g i ≠ g 0 := pair_ne m.col.toFiveFrame
      ((show rim ⊆ seven by decide) m.ir) (by decide)
      (by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    exact disjoint_left.mp (mem_filter.mp he).2 (original_mem ne h) (mem_singleton_self _)
  rw [m.col.folded,mem_insert,mem_insert] at hr
  rw [mem_insert]
  rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

theorem fold_deg {U : System α} (su : U ⊆ J) (xa : x ∉ verts A)
    {Y : System α} (back : ∀ e ∈ U, e.image (fold g) ∈ Y → e ∈ A) :
    deg U x ≤ deg (T \ Y) x + if x ∈ P j then 1 else 0 := by
  let Z := insert (insert (g j) (P j)) (T \ Y)
  have h : deg U x ≤ deg Z x := by
    have en : ∀ e ∈ U.filter (x ∈ ·), e ∈ N \ A := fun e he =>
      mem_sdiff.mpr ⟨(mem_filter.mp (su (mem_filter.mp he).1)).1,
        fun a => xa (mem_verts_of_mem a (mem_filter.mp he).2)⟩
    apply card_le_card_of_injOn (Finset.image (fold g))
    · intro e he
      obtain ⟨eu,xe⟩ := mem_filter.mp he
      have na := (mem_sdiff.mp (en e he)).2
      refine mem_filter.mpr ⟨?_,mem_image.mpr ⟨x,xe,ite_eq_right (fun (eq : x = g 3) =>
        xa (eq.symm ▸ (m.col.point (by decide : 3 ∈ rim)).1))⟩⟩
      exact mem_insert.mpr ((mem_insert.mp (m.fold_mem (su eu) na)).imp_right
        fun t => mem_sdiff.mpr ⟨t,fun y => na (back e eu y)⟩)
    exact fun e he f hf => m.fold_inj (en e he) (en f hf)
  have ne : x ≠ g j := fun eq => xa (eq.symm ▸ (m.col.point m.jr).1)
  apply h.trans
  unfold deg Z
  rw [filter_insert]
  simp only [mem_insert,ne,false_or]
  split
  · exact card_insert_le ..
  exact le_rfl

end JSP621.Score.ColumnEdit
