module
public import JSP621.ColumnClass

/-! The equality conditions for shortening one exterior edge to
a terminal pair. A far point can occur only in an undistinguished
component. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Obstruction FiveFrame Five Exterior
variable {α : Type*} [DecidableEq α] {N A H W K : System α} {g : ℕ → α}
  {i j : ℕ} {e f : Finset α} {x y r s w : α}

def Far (K : System α) (V X : Finset α) (x : α) :=
  ∀ C ∈ comps K, x ∈ verts C → Disjoint (verts C) V ∧ X ∉ C

def ShortBound (K T : System α) (V : Finset α) (x y r s w : α) :=
  let j := ((T.erase {x,y,w}) \ K).card
  j ≤ 2 ∧ (0 < j → ∀ C ∈ comps K, {x,y} ∈ C → Disjoint (verts C) V) ∧
  (j = 0 → (∀ C ∈ comps K, {x,y} ∈ C → Disjoint (verts C) V) ∨ Far K V {x,y} s) ∧
  (j = 2 → Far K V {x,y} r ∧ Far K V {x,y} s ∧ Far K V {x,y} w)

local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "U" => ends N A g
variable (d : CleanColumn N A g)
include d

private theorem rank_two (hi : i ∈ Obstruction.rim) : rank B (P i) = 2 :=
  rank_pair d.exterior_class.1 d.exterior_class.2.1 (d.single (d.sing i hi)).1

private theorem too_low (h : FiveHost H N A) {Z : Finset α} (rz : rank B Z ≤ 4)
    (sub : U ⊆ Z) (bad : (P 1 ⊆ Z ∧ P 3 ⊆ Z) ∨ (P 0 ⊆ Z ∧ P 2 ⊆ Z)) : False := by
  have hi := d.rank_lower h.gap d.sing
  have rc : Obstruction.rim.card = 6 := by decide
  have s4 : P 4 ⊆ Z := subset_union_left.trans sub
  have s5 : P 5 ⊆ Z := subset_union_right.trans sub
  have shared (k l m : ℕ) (hk : k ∈ Obstruction.rim) (hl : l ∈ Obstruction.rim)
      (ne : k ≠ l) (u : Meet B (P k) (P m)) (v : Meet B (P l) (P m))
      {R : Finset α} (kr : P k ⊆ R) (lr : P l ⊆ R) : rank B (R ∪ P m) = rank B R :=
    u.generate v (d.distinct (d.sing _ hk) (d.sing _ hl) ne) (d.rank_two hk)
      (d.rank_two hl) kr lr
  have adj (k l : ℕ) (kl : {k,l} ∈ linkedPairs) : Meet B (P k) (P l) :=
    Or.inr (d.witness _ _ kl).2
  have cover {k l : ℕ} (sub : ∀ i ∈ Obstruction.rim, P i ⊆ Z ∪ P k ∪ P l)
      (ek : rank B (Z ∪ P k) = rank B Z)
      (el : rank B (Z ∪ P k ∪ P l) = rank B (Z ∪ P k)) : False := by
    have ub := hi.trans (rank_mono B (biUnion_subset.mpr sub))
    rw [el,ek] at ub
    omega
  have cases : ∀ i ∈ Obstruction.rim, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases bad with ⟨s1,s3⟩|⟨s0,s2⟩
  · apply cover (k:=0) (l:=2) _ (shared 3 5 0 (by decide) (by decide) (by decide)
      d.meet03.symm (adj 5 0 (by decide)) s3 s5)
      (shared 1 5 2 (by decide) (by decide) (by decide) (adj 1 2 (by decide))
        (adj 5 2 (by decide)) (s1.trans subset_union_left) (s5.trans subset_union_left))
    intro i hi
    rcases cases i hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact subset_union_right.trans subset_union_left
    · exact (s1.trans subset_union_left).trans subset_union_left
    · exact subset_union_right
    · exact (s3.trans subset_union_left).trans subset_union_left
    · exact (s4.trans subset_union_left).trans subset_union_left
    exact (s5.trans subset_union_left).trans subset_union_left
  apply cover (k:=1) (l:=3) _ (shared 2 4 1 (by decide) (by decide) (by decide)
    (adj 2 1 (by decide)) (adj 4 1 (by decide)) s2 s4)
    (shared 0 4 3 (by decide) (by decide) (by decide) d.meet03
      (adj 4 3 (by decide)) (s0.trans subset_union_left) (s4.trans subset_union_left))
  intro i hi
  rcases cases i hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (s0.trans subset_union_left).trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · exact (s2.trans subset_union_left).trans subset_union_left
  · exact subset_union_right
  · exact (s4.trans subset_union_left).trans subset_union_left
  exact (s5.trans subset_union_left).trans subset_union_left

theorem avoiding (h : FiveHost H N A) (xe : x ∈ e) (ye : y ∈ e)
    (xp : x ∈ P 4) (yp : y ∈ P 5) :
    (∃ i ∈ ({1,3} : Finset ℕ), ∃ W ⊆ B, Realized W (P 4) (P i) ∧ e ∉ W) ∧
    (∃ i ∈ ({0,2} : Finset ℕ), ∃ W ⊆ B, Realized W (P 5) (P i) ∧ e ∉ W) := by
  obtain ⟨J,_,Z,sz,hj,rz,hf⟩ := closed_extension B U
  have small : rank B Z ≤ 4 := rz.le.trans ((rank_card B U).trans (by rw [d.ends_card];decide))
  have dis := d.apart 4 (by decide) 5 (by decide) (by decide)
  have force {i j : ℕ} (ij : {i,j} ∈ linkedPairs) (hz : P i ⊆ Z) {z : α} (ze : z ∈ e)
      (zz : z ∈ Z) (no : z ∉ P i) (bad : ∀ W ⊆ B, Realized W (P i) (P j) → e ∈ W) :
      P j ⊆ Z := by
    obtain ⟨W,wb,real⟩ := (d.witness i j ij).2
    by_contra ng
    have eq := (real.witness.outside wb hj hf hz ng).2
    have out : z ∈ support W \ Z := eq.symm ▸ mem_sdiff.mpr
      ⟨mem_verts_of_mem (bad _ wb real) ze,no⟩
    exact (mem_sdiff.mp out).2 zz
  constructor
  · by_contra! no
    apply d.too_low h small sz
    left
    have aux (k : ℕ) (hk : k ∈ ({1,3} : Finset ℕ)) (l : {4,k} ∈ linkedPairs) :=
      force l (subset_union_left.trans sz) ye (sz (mem_union_right _ yp))
        (disjoint_right.mp dis yp) (no k hk)
    exact ⟨aux 1 (by decide) (by decide),aux 3 (by decide) (by decide)⟩
  by_contra! no
  apply d.too_low h small sz
  right
  have aux (k : ℕ) (hk : k ∈ ({0,2} : Finset ℕ)) (l : {5,k} ∈ linkedPairs) :=
    force l (subset_union_right.trans sz) xe (sz (mem_union_left _ xp))
      (disjoint_left.mp dis xp) (no k hk)
  exact ⟨aux 0 (by decide) (by decide),aux 2 (by decide) (by decide)⟩

end JSP621.Score.CleanColumn
