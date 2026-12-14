module
public import JSP621.OpenSpokes
public import JSP621.Realized

/-! Both kinds of exterior witness prevent four simultaneous obstructions.
The F witness either puts two spokes through the same terminal in one
copy, or forces a forbidden pair. The Q witness forces a spoke collision. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {B D : System α} {U A P : Finset α}
  {W : α → System α} {n : ℕ}

private theorem map_row {S : System (Fin n)} {f : Fin n ↪ α}
    (sub : S.map (rowEmbedding f) ⊆ B) {i j k : Fin n} (h : {i,j,k} ∈ S) :
    {f i,f j,f k} ∈ B := by
  have s := sub (mem_map_of_mem (rowEmbedding f) h)
  change ({i,j,k} : Finset _).map f ∈ B at s
  simpa only [map_insert,map_singleton] using s

private theorem row_ne (f : Fin n ↪ α) {i j k l m r : Fin n}
    (ne : ({i,j,k} : Finset _) ≠ {l,m,r}) : ({f i,f j,f k} : Finset α) ≠ {f l,f m,f r} := by
  intro h
  apply ne
  exact map_injective f (by simpa only [map_insert,map_singleton] using h)

namespace Rows
variable (d : Rows B U W)
include d

private theorem no_f (f : Fin 6 ↪ α) (sub : FRows.map (rowEmbedding f) ⊆ B)
    (au : A ⊆ U) (np : ∀ e ∈ B, ¬ P ⊆ e)
    (pair : (A = {f 0,f 1} ∧ P = {f 2,f 3}) ∨ (P = {f 0,f 1} ∧ A = {f 2,f 3})) :
    False := by
  have e := map_row sub (show {0,2,4} ∈ FRows by decide)
  have m := map_row sub (show {0,3,5} ∈ FRows by decide)
  have h := map_row sub (show {1,4,5} ∈ FRows by decide)
  have ne : ({f 0,f 2,f 4} : Finset α) ≠ {f 0,f 3,f 5} := row_ne f (by decide)
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h0 : f 0 ∈ U := au (by simp)
    have h1 : f 1 ∈ U := au (by simp)
    obtain ⟨z,hz,ez⟩ := d.locate h0 e (by simp)
    have o4 : f 4 ∉ U := d.off h0 e (by simp) (by simp) (f.injective.ne (by decide))
    have o5 : f 5 ∉ U := d.off h0 m (by simp) (by simp) (f.injective.ne (by decide))
    have hh := d.join hz ez (by simp) o4 h1 h (by simp) (by simp)
    have mz := d.join hz hh (by simp) o5 h0 m (by simp) (by simp)
    exact ne (d.unique hz ez mz h0 (by simp) (by simp))
  have h2 : f 2 ∈ U := au (by simp)
  have h3 : f 3 ∈ U := au (by simp)
  obtain ⟨z,hz,ez⟩ := d.locate h2 e (by simp)
  have o0 : f 0 ∉ U := d.off h2 e (by simp) (by simp) (f.injective.ne (by decide))
  have o4 : f 4 ∉ U := d.off h2 e (by simp) (by simp) (f.injective.ne (by decide))
  have o5 : f 5 ∉ U := d.off h3 m (by simp) (by simp) (f.injective.ne (by decide))
  have mz := d.join hz ez (by simp) o0 h3 m (by simp) (by simp)
  have both := d.complete (c := f 0) hz ez mz ne h2 (by simp) h3 (by simp)
    (by simp) (by simp) (by simp) (by simp) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) o4 o5 h (by simp) (by simp)
  obtain ⟨k,hk,a,b⟩ := both.2 (f 1) (by simp) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  exact np _ hk (insert_subset a (singleton_subset_iff.mpr b))

private theorem no_q (f : Fin 7 ↪ α) (sub : QRows.map (rowEmbedding f) ⊆ B)
    {x y s r a b c : Fin 7} (hx : f x ∈ U) (hy : f y ∈ U)
    (e0 : {s,y,a} ∈ QRows) (m0 : {x,a,b} ∈ QRows)
    (h0 : {s,b,c} ∈ QRows) (j0 : {x,c,r} ∈ QRows)
    (ne0 : ({s,y,a} : Finset _) ≠ {x,a,b}) (ne1 : ({x,a,b} : Finset _) ≠ {x,c,r})
    (ay : a ≠ y) (sy : s ≠ y) (bx : b ≠ x) (cx : c ≠ x)
    (sa : s ≠ a) (ba : b ≠ a) (sb : s ≠ b) : False := by
  have e := map_row sub e0
  have m := map_row sub m0
  have h := map_row sub h0
  have j := map_row sub j0
  obtain ⟨z,hz,ez⟩ := d.locate hy e (by simp)
  have oa : f a ∉ U := d.off hy e (by simp) (by simp) (f.injective.ne ay)
  have os : f s ∉ U := d.off hy e (by simp) (by simp) (f.injective.ne sy)
  have ob : f b ∉ U := d.off hx m (by simp) (by simp) (f.injective.ne bx)
  have oc : f c ∉ U := d.off hx j (by simp) (by simp) (f.injective.ne cx)
  have mz := d.join hz ez (by simp) oa hx m (by simp) (by simp)
  have both := d.complete (c := f a) hz ez mz (row_ne f ne0) hy (by simp) hx (by simp)
    (by simp) (by simp) (by simp) (by simp) (f.injective.ne sa)
    (f.injective.ne ba) (f.injective.ne sb) os ob h (by simp) (by simp)
  have jz := d.join hz both.1 (by simp) oc hx j (by simp) (by simp)
  exact row_ne f ne1 (d.unique hz mz jz hx (by simp) (by simp))

theorem no_witness (real : Realized D A P) (db : D ⊆ B)
    (au : A ⊆ U) (np : ∀ e ∈ B, ¬ P ⊆ e) : False := by
  rcases real with ⟨f,rfl,pair⟩|⟨f,rfl,pair⟩
  · exact d.no_f f db au np pair
  rcases pair with ⟨rfl,_⟩|⟨_,rfl⟩
  · apply d.no_q f db (x := 0) (y := 1) (a := 4) (b := 5) (c := 6) (s := 2) (r := 3)
      (au (by simp)) (au (by simp)) <;> decide
  apply d.no_q f db (x := 2) (y := 3) (a := 6) (b := 5) (c := 4) (s := 0) (r := 1)
    (au (by simp)) (au (by simp)) <;> decide

end Rows

theorem FourSet.existing (d : FourSet B U) (real : Realized D A P) (db : D ⊆ B)
    (au : A ⊆ U) (np : ∀ e ∈ B, ¬ P ⊆ e) : ∃ x ∈ U, ClassQ (insert (U.erase x) B) := by
  classical
  by_contra! no
  choose! W hW using fun x hx => d.open_row hx (no x hx)
  exact (show Rows B U W from ⟨d,hW⟩).no_witness real db au np

end JSP621.Score
