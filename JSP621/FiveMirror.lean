module
public import JSP621.FiveRank

/-! The two merges adjacent to the sole double arm. Reflection swaps
the two three-pair subsets and leaves the double arm unchanged. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {i : ℕ} {σ : ℕ → ℕ} {D : System ℕ}

def mirror (i : ℕ) := if i < 6 then cycleIndex ((7 - cycleIndex i) % 6) else i

theorem mirror_label : Label five five mirror := by
  have inj : ∀ i ∈ seven, ∀ j ∈ seven, mirror i = mirror j → i = j := by decide
  refine ⟨?_,by decide⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => inj i hi j hj

theorem reflected (a : FiveFrame N A g) : FiveFrame N A (g ∘ mirror) :=
  a.relabel mirror_label (by decide)

theorem transformed (a : FiveFrame N A g) (lab : Label five five σ) (perm : rim.image σ = rim)
    (sub : D ⊆ opposition) (eq : D.image (image σ) = doubles N A g) :
    doubles N A (g ∘ σ) = D := by
  have inj : Set.InjOn (image σ) ↑opposition := by
    intro i hi j hj
    have sb : ∀ r ∈ opposition, r ⊆ verts five := by decide
    exact (image_eq_image_iff_of_injOn lab.inj (sb i hi) (sb j hj)).mp
  exact (image_eq_image_iff_of_injOn inj (a.relabel lab perm).matching.1 sub).mp
    ((doubles_map N A g lab perm).trans eq.symm)

theorem reflect_single (a : FiveFrame N A g) (eq : doubles N A g = {{0,3}}) :
    doubles N A (g ∘ mirror) = {{0,3}} :=
  a.transformed mirror_label (by decide) (by decide) (by rw [eq];decide)

theorem shift_single (a : FiveFrame N A g) (eq : doubles N A g = {{0,3}}) :
    doubles N A (g ∘ rotate 5) = {{3,4}} :=
  a.transformed (rotation (by decide)) (by decide) (by decide) (by rw [eq];decide)

theorem off_comp (N A : System α) (g : ℕ → α) (σ : ℕ → ℕ) (I : Finset ℕ) :
    I.biUnion (offPair N A (g ∘ σ)) = (I.image σ).biUnion (offPair N A g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨σ i,mem_image_of_mem _ hi,xi⟩
  intro hx
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_biUnion.mpr ⟨i,hi,xj⟩

local notation "B" => (del N (verts A))
local notation "P" => (offPair N A g)

theorem rank_conflict (a : FiveFrame N A g) (eq : doubles N A g = {{0,3}})
    (gap : ∀ C ⊆ N, C.Nonempty → C.card + 1 ≤ (verts C).card)
    (left : rank B (({1,4,5} : Finset ℕ).biUnion P) ≤ 2)
    (right : rank B (({2,4,5} : Finset ℕ).biUnion P) ≤ 2) : False := by
  let I : Finset ℕ := {1,4,5}
  let J : Finset ℕ := {2,4,5}
  have all : ∀ i ∈ I ∪ J, {i} ∈ groups N A g := by rw [a.groups_eq,eq];decide
  have lo := a.rank_lower gap all
  rw [show (I ∪ J).card = 4 by decide,union_biUnion] at lo
  have mid : P 4 ⊆ I.biUnion P ∩ J.biUnion P := fun _ hx => mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨4,by decide,hx⟩,mem_biUnion.mpr ⟨4,by decide,hx⟩⟩
  have cl := a.exterior_class
  have le := rank_mono B mid
  rw [rank_pair cl.1 cl.2.1 (a.single (all 4 (by decide))).1] at le
  have bound := rank_submod B (I.biUnion P) (J.biUnion P)
  change rank B (I.biUnion P) ≤ 2 at left
  change rank B (J.biUnion P) ≤ 2 at right
  omega

theorem no_single (a : FiveFrame N A g) (eq : doubles N A g = {{0,3}})
    (gap : ∀ C ⊆ N, C.Nonempty → C.card + 1 ≤ (verts C).card)
    (bad : ∀ l : ℕ → α, FiveFrame N A l → doubles N A l = {{3,4}} →
      rank B (({0,1,2} : Finset ℕ).biUnion (offPair N A l)) ≤ 2) : False := by
  have left := bad _ (a.rotated (by decide : 5 ∈ rim)) (a.shift_single eq)
  have right := bad _ (a.reflected.rotated (by decide : 5 ∈ rim))
    (a.reflected.shift_single (a.reflect_single eq))
  have first : ({0,1,2} : Finset ℕ).image (rotate 5) = {1,4,5} := by decide
  have second : ({1,4,5} : Finset ℕ).image mirror = {2,4,5} := by decide
  rw [off_comp,first] at left
  rw [off_comp,first,off_comp,second] at right
  exact a.rank_conflict eq gap left right

end JSP621.Score.FiveFrame
