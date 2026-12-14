module
public import JSP621.LowTrace

/-! Each six-hit layout already forces an F in the host. The maps use
the first copy in the corresponding entry of Block.copies. -/
@[expose] public section
namespace JSP621.Score.LowBase
open E757 PA757 Finset Packing Block P3Base
variable {α : Type*} [DecidableEq α] {N B : System α} {x : α}
  {k : Fin 3} {g : ℕ → α}

private def F : System (Fin 7) := {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}

private def order (b : Fin 3) (L : System ℕ) : Fin 7 → ℕ :=
  if b = 0 then
    if {3,8} ∈ L then ![9,0,6,5,8,7,4] else ![8,0,7,5,9,6,4]
  else if b = 1 then
    if {3,8} ∈ L then ![8,0,3,4,6,9,7] else ![9,0,3,5,6,8,7]
  else
    if {3,6} ∈ L then ![9,0,5,4,6,7,8] else ![7,0,6,3,5,9,8]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem table : ∀ b : Fin 3, ∀ L ∈ sixHits b,
    (∀ i, order b L i ∈ insert 0 Block.interior) ∧
    (∀ i j, order b L i = order b L j → i = j) ∧
    (∀ e ∈ F, e.image (order b L) ∈ Block.core b L) ∧
    (∀ P ∈ L, P.card = 2) := by
  decide +kernel

def extend (x : α) (g : ℕ → α) (i : ℕ) := if i = 0 then x else g i

theorem extension (d : LowBase N B x k g) :
    Set.InjOn (extend x g) ↑(insert 0 Block.interior) := by
  intro i hi j hj eq
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · rfl
  · have ne : j ≠ 0 := fun eq => (by decide : 0 ∉ Block.interior) (eq ▸ hj)
    simp [extend,ne] at eq
    exact (d.inside_not_x (eq.symm ▸ mem_image_of_mem g hj)).elim
  · have ne : i ≠ 0 := fun eq => (by decide : 0 ∉ Block.interior) (eq ▸ hi)
    simp [extend,ne] at eq
    exact (d.inside_not_x (eq ▸ mem_image_of_mem g hi)).elim
  have i0 : i ≠ 0 := fun eq => (by decide : 0 ∉ Block.interior) (eq ▸ hi)
  have j0 : j ≠ 0 := fun eq => (by decide : 0 ∉ Block.interior) (eq ▸ hj)
  simp [extend,i0,j0] at eq
  exact d.inj (mem_union_right _ hi) (mem_union_right _ hj) eq

theorem six_support (d : LowBase N B x k g) (six : traces N B g ∈ sixHits k)
    {r : Finset ℕ} (hr : r ∈ Block.core k (traces N B g)) :
    r.image (extend x g) ∈ N := by
  have ext : ∀ r : Finset ℕ, r ⊆ Block.interior → r.image (extend x g) = r.image g := by
    intro r sub
    exact image_congr fun i hi => ite_eq_right (fun eq : i = 0 =>
      (by decide : 0 ∉ Block.interior) (eq ▸ sub hi))
  rcases mem_union.mp hr with hb|hl
  · obtain ⟨rb,off⟩ := mem_filter.mp hb
    have sub : r ⊆ Block.interior := fun i hi => (mem_union.mp (label_mem rb hi)).resolve_left
      (disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr off) hi)
    have bn : B ⊆ N := by rw [d.star];exact del_subset _ _
    rw [ext r sub]
    exact bn (d.block (mem_image_of_mem _ rb))
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hl
  have size := (table k _ six).2.2.2 P hP
  obtain ⟨e,he,rfl⟩ := mem_image.mp hP
  rw [image_insert,ext (traceOn g e) (filter_subset _ _),trace_image]
  have eq : e ∩ inside g = e.erase x := by
    refine eq_of_subset_of_card_le ?_ (by rw [d.size2 he,← d.trace_count,size])
    intro y hy
    exact mem_erase.mpr ⟨fun eq => d.inside_not_x (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
  rw [eq,show extend x g 0 = x from rfl,insert_erase (d.x_in he)]
  exact (mem_sdiff.mp he).1

theorem six_false (d : LowBase N B x k g) (six : traces N B g ∈ sixHits k)
    (free : F7Free N) : False := by
  let m := order k (traces N B g)
  obtain ⟨sub,inj,s,-⟩ := table k _ six
  have all : ∀ r ∈ F, r.image (extend x g ∘ m) ∈ N := by
    intro r hr
    rw [← image_image]
    exact d.six_support six (s r hr)
  apply free (extend x g ∘ m) (fun i j eq => inj i j (d.extension (sub i) (sub j) eq))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using all {0,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using all {0,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using all {0,5,6} (by decide)
  · simpa only [image_insert,image_singleton] using all {1,3,5} (by decide)
  simpa only [image_insert,image_singleton] using all {2,4,6} (by decide)

end JSP621.Score.LowBase
