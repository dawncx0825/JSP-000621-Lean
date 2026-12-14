module
public import JSP621.FiveFrame

/-! Opposite arms with a common off-point can be replaced by a
single triple. The second identified point supplies a fresh leaf. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α} {w u v : α}

def pair (N A : System α) (g : ℕ → α) (w : α) :=
  insert {g 0,g 1,g 2} (insert {g 6,g 4,g 5}
    (insert {g 3,g 0,w} (del (N \ A) {g 0,g 3})))

local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "V" => insert (g 0) (insert (g 1) (Singleton.singleton (g 2) : Finset α))
local notation "L" => insert (g 6) (insert (g 4) (Singleton.singleton (g 5) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))

private theorem add (G : System α) {x y z : α} (cl : ClassQ G)
    (fresh : x ∉ verts G) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (avoid : ∀ e ∈ G, y ∈ e → z ∉ e) : ClassQ (insert {x,y,z} G) := by
  apply cl.add_leaf fresh (mem_insert_self _ _) (by simp [xy,xz,yz])
  intro e he
  have no : x ∉ e := fun h => fresh (mem_verts_of_mem he h)
  have a := avoid _ he
  apply card_le_one.mpr
  intro u hu v hv
  simp only [mem_inter,mem_insert,mem_singleton] at hu hv
  grind

variable (a : FiveFrame N A g)
include a

theorem pair_ne {i j : ℕ} (hi : i ∈ seven) (hj : j ∈ seven) (dif : i ≠ j) :
    g i ≠ g j := fun e => dif (a.inj hi hj e)

theorem pair_class (hw : w ∉ verts A)
    (apart : ∀ e ∈ N \ A, g 1 ∈ e → g 2 ∉ e) : ClassQ (pair N A g w) := by
  have n01 : g 0 ≠ g 1 := pair_ne a (by decide) (by decide) (by decide)
  have n02 : g 0 ≠ g 2 := pair_ne a (by decide) (by decide) (by decide)
  have n03 : g 0 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n04 : g 0 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n05 : g 0 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n06 : g 0 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n12 : g 1 ≠ g 2 := pair_ne a (by decide) (by decide) (by decide)
  have n13 : g 1 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n14 : g 1 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n15 : g 1 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n16 : g 1 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n23 : g 2 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n34 : g 3 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n35 : g 3 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n36 : g 3 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n0w : g 0 ≠ w := fun h => hw (h ▸ a.label.vertex (by decide))
  have n3w : g 3 ≠ w := fun h => hw (h ▸ a.label.vertex (by decide))
  have l : L ∈ A := by
    simpa only [image_insert,image_singleton] using a.label.edge (show {6,4,5} ∈ five by decide)
  have c : ClassQ (insert L D) := by
    apply (a.del_ok 0 (by decide)).1.sub
    apply insert_subset (mem_del_of_not_mem (a.sub l) (by simp [n04,n05,n06]))
    intro e he
    obtain ⟨he,off⟩ := mem_filter.mp he
    exact mem_del_of_not_mem (mem_sdiff.mp he).1 fun hx => disjoint_left.mp off hx (by simp)
  have zero : g 0 ∉ verts D := fun h => disjoint_left.mp
    (disjoint_verts_del _ _) h (mem_insert_self _ _)
  have three : g 3 ∉ verts D := fun h => disjoint_left.mp
    (disjoint_verts_del _ _) h (by simp)
  have z : g 0 ∉ verts (insert L D) := by rw [verts_insert]; simp [n04,n05,n06,zero]
  have c' := add _ c z n01 n02 n12 (by
    intro e he h1
    rcases mem_insert.mp he with rfl|he
    · simp [n14,n15,n16] at h1
    exact apart _ (mem_filter.mp he).1 h1)
  have q : g 3 ∉ verts (insert V (insert L D)) := by
    rw [verts_insert,verts_insert]
    simp [n03.symm,n13.symm,n23.symm,n34,n35,n36,three]
  rw [pair,insert_comm L Q,insert_comm V Q]
  apply add _ c' q n03.symm n3w n0w
  intro e he h0 hw'
  rcases mem_insert.mp he with rfl|he
  · simp only [mem_insert,mem_singleton] at hw'
    rcases hw' with rfl|rfl|rfl <;> exact hw (a.label.vertex (by decide))
  exact z (mem_verts_of_mem he h0)

end JSP621.Score.Five
