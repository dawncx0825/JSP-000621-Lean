module
public import JSP621.CopySix
public import JSP621.JointCut

/-! The deletion at a rim vertex leaves a connected copy remnant.
Its gap is three, while two components would require gap at least
four. The essential host is then compatible
after this deletion, conditional on the joint prescription hypothesis. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {N H G A : System α} {T : Finset α} {v : α}

theorem Copy.after_rim (a : Copy A) (hl : IsL3 N) (sa : A ⊆ N)
    (hv : v ∈ verts A) (dv : deg A v = 2) :
    verts (del A {v}) = (verts A).erase v ∧ Connected (del A {v}) := by
  have support := survives_delete hl sa a.low v
  have n := a.count
  have rem := card_eq_card_del_add_deg A v
  have count : (verts (del A {v})).card = (del A {v}).card + 3 := by
    rw [support,card_erase_of_mem hv,a.gap]
    omega
  have low : ∀ D ⊆ del A {v}, D.Nonempty → D.card + 2 ≤ (verts D).card := by
    intro D s ne
    by_cases many : 2 ≤ D.card
    · exact (Nat.le_succ _).trans (a.strict_gap (lt_of_le_of_lt s (del_strict hv)) many)
    obtain ⟨e,he⟩ := ne
    have := card_le_card (show e ⊆ verts D from fun _ h => mem_verts_of_mem he h)
    rw [hl.card3 _ (sa (del_subset _ _ (s he)))] at this
    omega
  refine ⟨support,card_pos.mp (by omega),?_⟩
  intro B C nb nc dis eq
  have sb : B ⊆ del A {v} := eq ▸ subset_union_left
  have sc : C ⊆ del A {v} := eq ▸ subset_union_right
  have := low B sb nb
  have := low C sc nc
  rw [← eq,verts_union,card_union_of_disjoint dis] at count
  rw [← eq,card_union_of_disjoint dis] at rem
  have := card_union_add_card_inter (verts B) (verts C)
  omega

theorem Copy.spans (a : Copy A) (hl : IsL3 N) (sa : A ⊆ N)
    (ok : ClassQ (del N {v})) (hv : v ∈ verts A) (dv : deg A v = 2) :
    SpansTwo N v := by
  obtain ⟨vs,co⟩ := a.after_rim hl sa hv dv
  have sub : del A {v} ⊆ del N {v} := fun _ he =>
    mem_filter.mpr ⟨sa (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨D,hd,sd⟩ := contains_subsystem ok.1.edges_nonempty sub co
  obtain ⟨e,he,f,hf,ef⟩ := one_lt_card.mp (a.low _ hv)
  obtain ⟨he,ve⟩ := mem_filter.mp he
  obtain ⟨hf,vf⟩ := mem_filter.mp hf
  refine ⟨D,hd,e,sa he,ve,f,sa hf,vf,ef,?_⟩
  intro z hz nz
  apply verts_mono sd
  rw [vs]
  exact mem_erase.mpr ⟨nz,(mem_union.mp hz).elim (mem_verts_of_mem he) (mem_verts_of_mem hf)⟩

theorem Copy.no_near_low (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x}))
    (hv : v ∈ verts A) (rim : deg A v = 2) (dv : deg (insert T G) v = 3) :
    ¬ NearLow (insert T G) v := by
  intro low
  have h := d.host first rob (ok _ hv)
  have sm : size (insert T G) < size H := by have := d.small;omega
  have hx := verts_mono sa hv
  have cr := (h.clean hx dv low).1
  have co := (a.spans d.linear sa (ok _ hv) hv rim).connected h.co h.hn h.cr dv cr
  obtain ⟨k,g,b⟩ := h.near_base dv hx low co
  have miss := h.no_missing first sm (ok _ hv) dv b
  rcases b.classification miss with six|three
  · exact b.no_six six d first rob
  have lo := fun x hx => (d.host first rob (ok x hx)).subcubic (verts_mono sa hx)
  obtain ⟨supp,co'⟩ := a.after_rim d.linear sa hv rim
  exact b.three_false miss three sa hv lo supp co'

theorem Copy.rim_compatible (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x}))
    (hv : v ∈ verts A) (rim : deg A v = 2) (dv : deg (insert T G) v = 3) :
    Compatible (del (insert T G) {v}) ∧ tau (insert T G) = tau (del (insert T G) {v}) + 1 ∧
    Critical (del (insert T G) {v}) ∧ Connected (del (insert T G) {v}) ∧
    value unitCost (del (insert T G) {v}) = 2 := by
  have h := d.host first rob (ok _ hv)
  have sm : size (insert T G) < size H := by have := d.small;omega
  have small := (size_sub (del_subset (insert T G) {v})).trans_lt sm
  have hx := verts_mono sa hv
  obtain ⟨cr,val,_,_,_,cut,_⟩ := h.clean_of_no_boundary hx dv (j.no_boundary first (ok _ hv) small.le)
  have co := (a.spans d.linear sa (ok _ hv) hv rim).connected h.co h.hn h.cr dv cr
  refine ⟨?_,cut.drop,cr,co,val⟩
  rcases h.compatible_or_base first j sm (ok _ hv) hx dv co with yes|⟨k,g,b⟩
  · exact yes
  have miss := h.no_missing first sm (ok _ hv) dv b
  rcases b.classification miss with six|three
  · exact (b.no_six six d first rob).elim
  have lo := fun x hx => (d.host first rob (ok x hx)).subcubic (verts_mono sa hx)
  obtain ⟨supp,co'⟩ := a.after_rim d.linear sa hv rim
  exact (b.three_false miss three sa hv lo supp co').elim

end JSP621.Score
