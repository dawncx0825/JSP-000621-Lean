module
public import JSP621.QArms

/-! Fold one parity of the rim onto one of its own points. Exterior
pairs are unchanged. They determine the old arm uniquely, even when
distinct folded arms now share two points. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Obstruction
variable {α : Type*} [DecidableEq α] {N A K D : System α} {g : ℕ → α}
  {e r W : Finset α} {x z : α}

def pinch (W : Finset α) (z x : α) := if x ∈ W then z else x

def foldQ (N A : System α) (W : Finset α) (z : α) :=
  (N \ A).image (image (pinch W z))

structure QFold (N A : System α) (g : ℕ → α) (W : Finset α) (z : α) : Prop
    extends SingleArms N A g where
  rim : W ⊆ Obstruction.rim.image g
  three : W.card = 3
  cover : IsTransversal A W
  zw : z ∈ W

namespace QFold
local notation "R" => N \ A
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
variable (d : QFold N A g W z)
include d

theorem cardA : A.card = 6 := d.label.card.symm.trans (by decide)
theorem cardV : (verts A).card = 8 := d.label.points.symm.trans (by decide)

theorem rim_sub : Obstruction.rim.image g ⊆ V := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (d.point hi).1

theorem wv : W ⊆ V := d.rim.trans d.rim_sub

theorem arm_point (hx : x ∈ V) (he : e ∈ R) (xe : x ∈ e) :
    x ∈ Obstruction.rim.image g := by
  rw [← d.label.support] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem g (d.on_rim he (mem_filter.mpr
    ⟨(show verts six ⊆ eight by decide) hi,xe⟩))

theorem leaves (hx : x ∈ V) : deg (N \ A) x ≤ 1 := by
  have := split_degree d.sub x
  have := d.cub x hx
  have := (show Copy A from ⟨six,by simp,g,d.label⟩).low x hx
  omega

theorem meet (he : e ∈ R) : (e ∩ verts A).card ≤ 1 := by
  have sub : e ∩ verts A ⊆ (traceOn g e).image g := by
    intro x hx
    obtain ⟨xe,xv⟩ := mem_inter.mp hx
    rw [← d.label.support] at xv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xv
    exact mem_image_of_mem g (mem_filter.mpr ⟨(show verts six ⊆ eight by decide) hi,xe⟩)
  exact (card_le_card sub).trans (card_image_le.trans (d.one _ he))

theorem pair (he : e ∈ R) : 2 ≤ (e \ verts A).card := by
  have := d.meet he
  have := d.lin.card3 _ (mem_sdiff.mp he).1
  have := card_sdiff_add_card_inter e (verts A)
  omega

theorem outside (e : Finset α) : (e.image p) \ verts A = e \ verts A := by
  ext x
  rw [mem_sdiff,mem_sdiff]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  · obtain ⟨u,hu,eq⟩ := mem_image.mp h.1
    by_cases uw : u ∈ W
    · have ex : z = x := by simpa [pinch,uw] using eq
      exact (h.2 (ex ▸ d.wv d.zw)).elim
    exact (show u = x by simpa [pinch,uw] using eq) ▸ hu
  exact mem_image.mpr ⟨x,h.1,ite_eq_right (fun h' => h.2 (d.wv h'))⟩

theorem same_pair (he : e ∈ R) (hr : r ∈ R) (sub : e \ V ⊆ r) : e = r := by
  by_contra no
  have := (d.pair he).trans ((card_le_card (subset_inter sdiff_subset sub)).trans
    (d.lin.linear _ (mem_sdiff.mp he).1 _ (mem_sdiff.mp hr).1 no))
  omega

theorem map_inj : Set.InjOn (image p) ↑(N \ A) := by
  intro e he r hr eq
  exact d.same_pair he hr (by rw [← d.outside e,eq,d.outside];exact sdiff_subset)

theorem old (he : e ∈ R) (hm : e.image p ∈ R) : e.image p = e :=
  (d.same_pair he hm (by rw [← d.outside e];exact sdiff_subset)).symm

theorem unmoved (nz : z ∉ e.image p) : e.image p = e := by
  exact (image_congr (g:=id) fun i hi => show p i = i from ite_eq_right
    (fun h => nz (mem_image.mpr ⟨i,hi,ite_eq_left h⟩))).trans image_id

theorem moved (he : e ∈ R) (ne : e.image p ∉ R) :
    ∃ x ∈ W.erase z, x ∈ e := by
  by_contra! none
  have eq : e.image p = e := by
    refine (image_congr (g:=id) ?_).trans image_id
    intro i hi
    change p i = i
    unfold pinch
    split
    · next h => exact (by_contra fun n => none i (mem_erase.mpr ⟨Ne.symm n,h⟩) hi)
    rfl
  exact ne (eq.symm ▸ he)

theorem unique (he : e ∈ R) (xe : x ∈ e) (xv : x ∈ V) :
    ∀ r ∈ R, x ∈ r → r = e := by
  intro r hr xr
  exact card_le_one_iff.mp (d.leaves xv) (mem_filter.mpr ⟨hr,xr⟩) (mem_filter.mpr ⟨he,xe⟩)

theorem triple (he : e ∈ M) : e.card = 3 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  have inj : Set.InjOn p ↑r := by
    intro i hi j hj eq
    unfold pinch at eq
    split at eq <;> split at eq
    · next iw jw => exact card_le_one_iff.mp (d.meet hr) (mem_inter.mpr ⟨hi,d.wv iw⟩) (mem_inter.mpr ⟨hj,d.wv jw⟩)
    · next _ jn => exact (jn (eq ▸ d.zw)).elim
    · next ni _ => exact (ni (eq.symm ▸ d.zw)).elim
    exact eq
  rw [card_image_of_injOn inj,d.lin.card3 _ (mem_sdiff.mp hr).1]

theorem support (he : e ∈ M) (xe : x ∈ e) (xv : x ∈ V) :
    x = z ∨ x ∈ Obstruction.rim.image g \ W := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp xe
  by_cases uw : u ∈ W
  · exact Or.inl (ite_eq_left uw)
  simp only [pinch,uw,↓reduceIte] at xv ⊢
  exact Or.inr (mem_sdiff.mpr ⟨d.arm_point xv hr hu,uw⟩)

theorem no_z (he : e ∈ M) (nz : z ∉ e) : e ∈ R := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  rw [d.unmoved nz]
  exact hr

end QFold
end JSP621.Score
