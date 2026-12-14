module
public import JSP621.Gadget
/-! Each subfamily of the five new edges uses at least as many fresh
vertices as edges. On its own it also has the two required spare points. -/
@[expose] public section
namespace JSP621.Gadget
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : Fin 9 → α} {H : System α}

def fresh : Finset (Fin 9) := {0,1,2} ∪ {3,4,5}
theorem fresh_image (g : Fin 9 → α) : V g = fresh.image g := by
  rw [V,A,B,fresh,image_union]

set_option maxRecDepth 8192 in
theorem grid_count : ∀ J ∈ grid.powerset, 0 < J.card →
    J.card + 2 ≤ (verts J).card ∧ J.card ≤ (verts J ∩ fresh).card := by
  have empty : grid.powerset.filter (fun J => 0 < J.card ∧
      (J.card + 2 > (verts J).card ∨ J.card > (verts J ∩ fresh).card)) = ∅ := by
    decide +kernel
  intro J hJ ne
  by_contra! bad
  have := (show J ∈ grid.powerset.filter (fun K => 0 < K.card ∧
      (K.card + 2 > (verts K).card ∨ K.card > (verts K ∩ fresh).card)) from
    mem_filter.mpr ⟨hJ,ne,by omega⟩)
  rw [empty] at this
  exact notMem_empty _ this

theorem grid_sparse (hg : Function.Injective g) (hd : Disjoint (V g) (verts H))
    (hc : ClassQ H) : Sparse (R g ∪ H) := by
  intro S hs
  let J := grid.filter (fun e => e.image g ⊆ S)
  let K := H.filter (· ⊆ S)
  have cnt : ((R g ∪ H).filter (· ⊆ S)).card ≤ J.card + K.card := by
    have sub : (R g ∪ H).filter (· ⊆ S) ⊆ J.image (Finset.image g) ∪ K := by
      intro e he
      obtain ⟨he,hS⟩ := mem_filter.mp he
      rcases mem_union.mp he with he|he
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hS⟩,rfl⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨he,hS⟩)
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right card_image_le _)
  rcases J.eq_empty_or_nonempty with e|ne
  · have c : K.card + 2 ≤ S.card := hc.2.1 S hs
    rw [e,card_empty] at cnt;omega
  obtain ⟨m,n⟩ := grid_count J (mem_powerset.mpr (filter_subset _ _)) ne.card_pos
  have sv : (verts J).image g ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact (mem_filter.mp he).2 (mem_image_of_mem _ xe)
  rcases K.eq_empty_or_nonempty with e|nk
  · have := card_le_card sv
    rw [card_image_of_injective _ hg] at this
    rw [e,card_empty] at cnt
    omega
  have sk : K ⊆ H := filter_subset _ _
  have ks : verts K ⊆ S := by
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact (mem_filter.mp he).2 xe
  have dd : Disjoint ((verts J ∩ fresh).image g) (verts K) := by
    rw [fresh_image] at hd
    exact hd.mono (image_mono g inter_subset_right) (verts_mono sk)
  have sub : (verts J ∩ fresh).image g ∪ verts K ⊆ S :=
    union_subset ((image_mono g inter_subset_left).trans sv) ks
  have c := card_le_card sub
  rw [card_union_of_disjoint dd,card_image_of_injective _ hg] at c
  have := sparse_count (hc.1.mono sk) (sparse_subset hc.2.1 sk) nk
  omega

set_option maxRecDepth 8192 in
theorem new_size (hg : Function.Injective g) {e : Finset α} (he : e ∈ R g) :
    2 ≤ (e ∩ V g).card := by
  have t : ∀ f ∈ grid, 2 ≤ (f ∩ fresh).card := by decide +kernel
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  rw [fresh_image,← image_inter _ _ hg,card_image_of_injective _ hg]
  exact t _ ha

theorem union_linear (hg : Function.Injective g) (hd : Disjoint (V g) (verts H))
    (hc : ClassQ H) : IsL3 (R g ∪ H) := by
  have l := linear hg
  have mixed : ∀ e ∈ R g, ∀ f ∈ H, (e ∩ f).card ≤ 1 := by
    intro e he f hf
    have sub : e ∩ f ⊆ e \ V g := by
      intro w hw
      exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,fun h => disjoint_left.mp hd h
        (mem_verts_of_mem hf (mem_inter.mp hw).2)⟩
    have := card_le_card sub
    have := new_size hg he
    have := card_sdiff_add_card_inter e (V g)
    have := l.card3 _ he
    omega
  constructor
  · exact fun e he => (mem_union.mp he).elim (l.card3 _) (hc.1.1.card3 _)
  intro e he f hf ne
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
  · exact l.linear _ he _ hf ne
  · exact mixed _ he _ hf
  · rw [inter_comm];exact mixed _ hf _ he
  exact hc.1.1.linear _ he _ hf ne

end JSP621.Gadget
