module
public import JSP621.SharedCost
public import JSP621.ColumnPivot
public import JSP621.IntactOverlap

/-! Compressing the two end edges of a block gives the five-edge
obstruction. Each of its vertex pairs extends to a three-cover. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {O H : System α} {a : Occ α} {A B : Finset α}

def squash (k : Fin 3) (i : ℕ) : ℕ :=
  let t := if k = 0 then [3,5,6,8,7,9,4] else if k = 1 then [3,7,4,8,5,9,6] else [3,4,5,6,7,9,8]
  t[i]?.getD 0

set_option maxHeartbeats 4000000 in
private theorem sq : ∀ k : Fin 3,
    (∀ i ∈ verts five, squash k i ∈ interior) ∧
    (∀ i ∈ verts five, ∀ j ∈ verts five, squash k i = squash k j → i = j) ∧
    ∀ a ∈ base k, ∀ b ∈ base k, ¬ a ⊆ interior → ¬ b ⊆ interior → a ≠ b →
      (a ∩ b).Nonempty ∧ five.image (image (squash k)) =
        insert ((a ∪ b) ∩ interior) (((base k).erase a).erase b) := by
  decide +kernel

theorem Valid.squash (va : Valid O H a) (ha : A ∈ a.1) (hb : B ∈ a.1)
    (na : ¬ A ⊆ a.2) (nb : ¬ B ⊆ a.2) (ne : A ≠ B) :
    (A ∩ B).Nonempty ∧
      ∃ f, Label five (insert ((A ∪ B) ∩ a.2) ((a.1.erase A).erase B)) f := by
  obtain ⟨_,_,k,g,hg,he,hi⟩ := va
  rw [he] at ha hb ⊢
  rw [hi] at na nb ⊢
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨into,inj,test⟩ := sq k
  obtain ⟨⟨z,hz⟩,eq⟩ := test u hu v hv (fun sub => na (image_mono g sub))
    (fun sub => nb (image_mono g sub)) (fun t => ne (by rw [t]))
  refine ⟨⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hz).1,
    mem_image_of_mem _ (mem_inter.mp hz).2⟩⟩,g ∘ Score.squash k,
    fun i h j l e => inj i h j l (hg (mem_union_right _ (into i h))
      (mem_union_right _ (into j l)) e),?_⟩
  have map : five.image (image (g ∘ Score.squash k)) =
      (five.image (image (Score.squash k))).image (image g) := by
    rw [image_image]
    apply image_congr
    intro e _
    simp only [Function.comp_apply,image_image]
  have mid : ((u ∪ v) ∩ interior).image g = (u.image g ∪ v.image g) ∩ interior.image g := by
    ext x
    rw [←image_union,mem_inter]
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_inter.mp hy).1,mem_image_of_mem _ (mem_inter.mp hy).2⟩
    rintro ⟨h,l⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,same⟩ := mem_image.mp l
    have mem := (mem_union.mp hi).elim (fun h => label_mem hu h) (fun h => label_mem hv h)
    exact mem_image_of_mem g (mem_inter.mpr ⟨hi,hg (mem_union_right _ hj) mem same ▸ hj⟩)
  rw [map,eq,image_insert,mid]
  congr 1
  ext e
  simp only [mem_image,mem_erase,edges]
  constructor
  · rintro ⟨r,⟨nv,nu,hr⟩,rfl⟩
    exact ⟨fun h => nv (labels_inj hg k hr hv h),fun h => nu (labels_inj hg k hr hu h),r,hr,rfl⟩
  rintro ⟨nv,nu,r,hr,rfl⟩
  exact ⟨r,⟨fun h => nv (by rw [h]),fun h => nu (by rw [h]),hr⟩,rfl⟩

set_option maxHeartbeats 3000000 in
private theorem complete_five : ∀ i ∈ verts five, ∀ j ∈ verts five,
    ∃ U ∈ seven.powerset, U.card = 3 ∧ i ∈ U ∧ j ∈ U ∧
      ∀ e ∈ five, (e ∩ U).Nonempty := by decide +kernel

theorem Label.five_compatible {g : ℕ → α} (la : Label five H g) (t : tau H = 3) :
    Compatible H := by
  intro x hx y hy
  rw [←la.support] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨U,hu,n,iu,ju,hit⟩ := complete_five _ hi _ hj
  have sub := mem_powerset.mp hu
  rw [show seven = verts five by decide] at sub
  refine ⟨U.image g,⟨?_,by rw [card_image_of_injOn (la.inj.mono (coe_subset.mpr sub)),n,t]⟩,
    insert_subset (mem_image_of_mem _ iu) (singleton_subset_iff.mpr (mem_image_of_mem _ ju))⟩
  intro e he
  rw [←la.eq] at he
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv⟩ := hit _ hr
  exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hv).1,
    mem_image_of_mem _ (mem_inter.mp hv).2⟩⟩
end JSP621.Score
