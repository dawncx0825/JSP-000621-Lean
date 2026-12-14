module
public import JSP621.FiveGroups

/-! Rotating the opposition cycle suffices to normalize every matching.
The finite tests use only six rotations and the 64 subsets of the cycle. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {e : Finset α} {k : ℕ} {σ : ℕ → ℕ}

def cycleIndex (i : ℕ) := if i = 1 then 3 else if i = 3 then 1 else
  if i = 2 then 4 else if i = 4 then 2 else i

def rotate (k i : ℕ) : ℕ :=
  if i < 6 then cycleIndex ((cycleIndex i + k) % 6) else i

def patterns : Finset (System ℕ) :=
  {∅,{{0,3}},{{0,3},{1,2}},{{0,3},{2,5}},{{0,3},{2,5},{1,4}}}

set_option maxHeartbeats 1000000 in
private theorem rotations : ∀ k ∈ rim, rim.image (rotate k) = rim ∧
    (∀ i ∈ seven, ∀ j ∈ seven, rotate k i = rotate k j → i = j) ∧
    five.image (image (rotate k)) = five := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem normal_forms : ∀ D ∈ opposition.powerset,
    (∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → Disjoint P Q) →
    ∃ k ∈ rim, ∃ E ∈ patterns, E.image (image (rotate k)) = D := by
  decide +kernel

theorem rotation (hk : k ∈ rim) : Label five five (rotate k) := by
  refine ⟨?_,(rotations k hk).2.2⟩
  rw [show verts five = seven by decide]
  exact fun i hi j hj => (rotations k hk).2.1 i hi j hj

theorem relabel (a : FiveFrame N A g) (lab : Label five five σ) (perm : rim.image σ = rim) :
    FiveFrame N A (g ∘ σ) := by
  have reach : ∀ i ∈ rim, σ i ∈ rim := fun i hi => perm ▸ mem_image_of_mem _ hi
  exact ⟨lab.comp a.label,a.sub,a.lin,a.co,a.crit,a.cub,
    fun i hi => a.high _ (reach i hi),fun i hi => a.del_ok _ (reach i hi)⟩

theorem rotated (a : FiveFrame N A g) (hk : k ∈ rim) : FiveFrame N A (g ∘ rotate k) :=
  a.relabel (rotation hk) (rotations k hk).1

theorem doubles_map (N A : System α) (g : ℕ → α)
    (lab : Label five five σ) (perm : rim.image σ = rim) :
    (doubles N A (g ∘ σ)).image (image σ) = doubles N A g := by
  have inj : Set.InjOn σ ↑rim := lab.inj.mono
    (coe_subset.mpr (show rim ⊆ verts five by decide))
  have eq : ∀ e : Finset α, (track (g ∘ σ) e).image σ = track g e := by
    intro e
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨perm ▸ mem_image_of_mem _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    intro h
    obtain ⟨hi,ie⟩ := mem_filter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (perm.symm ▸ hi : i ∈ rim.image σ)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,ie⟩)
  ext P
  constructor
  · intro h
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hq,nq⟩ := mem_filter.mp hq
    have n := (card_image_of_injOn (inj.mono (coe_subset.mpr (group_sub hq)))).trans nq
    obtain ⟨ne,e,he,rfl⟩ := group_iff.mp hq
    exact mem_filter.mpr ⟨group_iff.mpr ⟨ne.image _,e,he,(eq e).symm⟩,n⟩
  intro hp
  obtain ⟨hp,np⟩ := mem_filter.mp hp
  obtain ⟨_,e,he,rfl⟩ := group_iff.mp hp
  have n : (track (g ∘ σ) e).card = 2 := by
    rw [← card_image_of_injOn (inj.mono (coe_subset.mpr (show track (g ∘ σ) e ⊆ rim from
      filter_subset _ _))),eq,np]
  exact mem_image.mpr ⟨track (g ∘ σ) e,mem_filter.mpr
    ⟨group_iff.mpr ⟨card_pos.mp (by rw [n];decide),e,he,rfl⟩,n⟩,eq e⟩

theorem classify (a : FiveFrame N A g) :
    ∃ l : ℕ → α, FiveFrame N A l ∧ (doubles N A l = ∅ ∨ doubles N A l = {{0,3}} ∨
      doubles N A l = {{0,3},{1,2}} ∨ doubles N A l = {{0,3},{2,5}} ∨
      doubles N A l = {{0,3},{2,5},{1,4}}) := by
  obtain ⟨k,hk,D,hd,eq⟩ := normal_forms _ (mem_powerset.mpr a.matching.1) a.matching.2
  let l := g ∘ rotate k
  have b : FiveFrame N A l := a.rotated hk
  have inj : Set.InjOn (image (rotate k)) ↑opposition := by
    intro i hi j hj
    have sb : ∀ r ∈ opposition, r ⊆ verts five := by decide
    exact (image_eq_image_iff_of_injOn (rotation hk).inj (sb i hi) (sb j hj)).mp
  have sb : ∀ D ∈ patterns, D ⊆ opposition := by decide
  have same : doubles N A l = D :=
    (image_eq_image_iff_of_injOn inj b.matching.1 (sb D hd)).mp
      ((doubles_map N A g (rotation hk) (rotations k hk).1).trans eq.symm)
  refine ⟨l,b,?_⟩
  rw [same]
  simpa only [patterns,mem_insert,mem_singleton] using hd

end JSP621.Score.FiveFrame
