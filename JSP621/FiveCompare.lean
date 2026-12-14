module
public import JSP621.FiveFrame
public import JSP621.MergeGeometry

/-! Ordinary replacement in §11.1. The former hub is the new leaf.
Only the port numbered 3 is identified, with port 0. This comparison
works for double arms as well, even before testing admissibility. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α} {U : Finset α}

def top (g : ℕ → α) : Finset α := {g 0,g 1,g 2}
def bot (g : ℕ → α) : Finset α := {g 6,g 4,g 5}
def fold (g : ℕ → α) := Merge.send (g 0) (g 3)
def model (N A : System α) (g : ℕ → α) :=
  insert (top g) (insert (bot g) (Merge.merged (N \ A) (g 0) (g 3)))

def pull (S : Finset ℕ) := rim.filter fun i => (if i = 3 then 0 else i) ∈ S

set_option maxHeartbeats 1500000 in
theorem cost_test : ∀ S ∈ seven.powerset, (({0,1,2} : Finset ℕ) ∩ S).Nonempty →
    (({6,4,5} : Finset ℕ) ∩ S).Nonempty → mergeCost (pull S) ≤ S.card := by
  decide +kernel

theorem comparison (a : FiveFrame N A g) (h : IsTransversal (model N A g) U) :
    tau N ≤ U.card + 1 := by
  let S := seven.filter fun i => g i ∈ U
  have topU : (({0,1,2} : Finset ℕ) ∩ S).Nonempty := by
    obtain ⟨x,hx⟩ := h (top g) (mem_insert_self _ _)
    obtain ⟨xt,xu⟩ := mem_inter.mp hx
    simp only [top,mem_insert,mem_singleton] at xt
    rcases xt with rfl|rfl|rfl
    · exact ⟨0,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
    · exact ⟨1,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
    exact ⟨2,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
  have botU : (({6,4,5} : Finset ℕ) ∩ S).Nonempty := by
    obtain ⟨x,hx⟩ := h (bot g) (mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨xt,xu⟩ := mem_inter.mp hx
    simp only [bot,mem_insert,mem_singleton] at xt
    rcases xt with rfl|rfl|rfl
    · exact ⟨6,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
    · exact ⟨4,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
    exact ⟨5,mem_inter.mpr ⟨by decide,mem_filter.mpr ⟨by decide,xu⟩⟩⟩
  obtain ⟨R,_,sub,le,cov⟩ := merge_comparison (pull S) (mem_powerset.mpr (filter_subset _ _))
  have gap := le.trans (Nat.add_le_add_right (cost_test S (mem_powerset.mpr (filter_subset _ _)) topU botU) 1)
  have meet : IsTransversal N ((U \ verts A) ∪ R.image g) := by
    intro e he
    by_cases ea : e ∈ A
    · rw [←a.label.eq] at ea
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ea
      obtain ⟨i,hi⟩ := cov d hd
      obtain ⟨id,ir⟩ := mem_inter.mp hi
      exact ⟨g i,mem_inter.mpr ⟨mem_image_of_mem _ id,mem_union_right _ (mem_image_of_mem _ ir)⟩⟩
    have en := mem_sdiff.mpr ⟨he,ea⟩
    have m : e.image (fold g) ∈ model N A g := mem_insert_of_mem
      (mem_insert_of_mem (mem_image_of_mem _ en))
    obtain ⟨p,hp⟩ := h _ m
    obtain ⟨pe,pu⟩ := mem_inter.mp hp
    obtain ⟨x,xe,rfl⟩ := mem_image.mp pe
    refine ⟨x,mem_inter.mpr ⟨xe,?_⟩⟩
    by_cases xa : x ∈ verts A
    · obtain ⟨i,hi,rfl⟩ := a.rim_of_external en xe xa
      apply mem_union_right
      apply mem_image_of_mem
      apply sub
      refine mem_filter.mpr ⟨hi,mem_filter.mpr ⟨?_,?_⟩⟩
      · split
        · decide
        exact (show rim ⊆ seven by decide) hi
      have eq : g i = g 3 ↔ i = 3 := ⟨fun h => a.inj ((show rim ⊆ seven by decide) hi)
        (by decide) h,congrArg _⟩
      simpa only [fold,Merge.send,eq,apply_ite g] using pu
    have ne : x ≠ g 3 := fun eq => xa (eq.symm ▸ a.label.vertex (by decide))
    exact mem_union_left _ (mem_sdiff.mpr ⟨by simpa [fold,Merge.send,ne] using pu,xa⟩)
  have ss : S.image g ⊆ U ∩ verts A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨iv,iu⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨iu,a.label.vertex ((show seven ⊆ verts five by decide) iv)⟩
  have n := card_le_card ss
  rw [card_image_of_injOn (a.inj.mono (coe_subset.mpr (filter_subset _ _)))] at n
  change S.card ≤ _ at n
  have := card_sdiff_add_card_inter U (verts A)
  have impr := (tau_le_card meet).trans (card_union_le _ _)
  have := card_image_le (f := g) (s := R)
  omega

theorem cost (a : FiveFrame N A g) (cl : ClassQ (model N A g)) :
    tau N ≤ tau (model N A g) + 1 := by
  obtain ⟨U,hu,_⟩ := exists_tauSet cl.1.edges_nonempty
  rw [←hu.2]
  exact comparison a hu.1
end JSP621.Score.Five
