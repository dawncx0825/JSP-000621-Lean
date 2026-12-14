module
public import JSP621.FivePeel

/-! The three alternatives after peeling. A failure on the top row
either has a rank certificate or needs two distinct bridges through
the identified point. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Merge Five
variable {α : Type*} [DecidableEq α] {N A J : System α} {g : ℕ → α}
  {e f : Finset α} {i : ℕ} {x : α}
namespace Diagram
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "G" => trimmed N A g
local notation "L" => stem N A g
local notation "P" => offPair N A g
local notation "V" => top g
local notation "B" => del N (verts A)
variable (d : Diagram N A g)
include d

theorem off (he : e ∈ G) (dis : Disjoint e V) : e ∈ B := by
  obtain ⟨hr,hbot⟩ := mem_filter.mp he
  have nz : g 0 ∉ e := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
  have old := original_edge hr nz
  refine mem_filter.mpr ⟨(mem_sdiff.mp old).1,disjoint_left.mpr ?_⟩
  intro x xe xa
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by
    rw [d.label.support]; exact xa)
  have ne : i ≠ 3 := by
    rintro rfl
    have xv := mem_verts_of_mem hr xe
    rw [support d.identified.vx d.identified.ne] at xv
    exact (mem_erase.mp xv).1 rfl
  have im : i ∈ ({0,1,2} ∪ {6,4,5} : Finset ℕ) :=
    (show (verts five).erase 3 ⊆ ({0,1,2} ∪ {6,4,5} : Finset ℕ) by decide)
      (mem_erase.mpr ⟨ne,hi⟩)
  have h : g i ∈ V ∪ bot g := by
    simpa only [top,bot,image_union,image_insert,image_singleton] using mem_image_of_mem g im
  exact (mem_union.mp h).elim (disjoint_left.mp dis xe) (disjoint_left.mp hbot xe)

theorem top_card : (V).card = 3 :=
  d.linear.card3 _ (mem_insert_self _ _)

theorem top_arm (he : e ∈ G) (ze : g 0 ∈ e) (xe : x ∈ e) (xv : x ∈ V) :
    x = g 0 :=
  card_le_one.mp (d.row_linear (mem_filter.mp he).1) _ (mem_inter.mpr ⟨xe,xv⟩) _
    (mem_inter.mpr ⟨ze,mem_insert_self _ _⟩)

theorem row_lift (cl : ClassQ L) : ClassQ G := by
  have gr : G ⊆ insert V R := fun _ he => mem_insert_of_mem (mem_filter.mp he).1
  have lin : IsL3 G := ⟨fun _ h => d.linear.card3 _ (gr h),
    fun _ h _ k => d.linear.linear _ (gr h) _ (gr k)⟩
  apply peel lin (del_subset _ _) cl
  intro e he ne
  have nd : ¬ Disjoint e {g 1,g 2} := fun h => ne (mem_filter.mpr ⟨he,h⟩)
  obtain ⟨x,xe,xp⟩ := not_disjoint_iff.mp nd
  have h : x ∈ ({1,2} : Finset ℕ).image g := by simpa using xp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨g i,xe,fun _ hf xf => (d.port_unique hi (mem_filter.mp hf).1 xf).trans
    (d.port_unique hi (mem_filter.mp he).1 xe).symm⟩

theorem exterior_cut (he : e ∈ B) : Disjoint e V :=
  (mem_filter.mp he).2.mono_right (fun _ hx => d.row_sub (mem_union_left _ hx))

theorem lost_rank (sub : J ⊆ G) (vj : V ⊆ verts J) (gap : (verts J).card < J.card + 3) :
    P 1 ⊆ verts J ∧ P 2 ⊆ verts J ∧
      ∀ X ⊆ verts J, Disjoint X V →
        Exterior.rank B X ≤ ((J.filter (g 0 ∈ ·)).card : ℤ) + 1 := by
  have on : ∀ i ∈ ({1,2} : Finset ℕ), P i ⊆ verts J := by
    intro i hi
    have iv : g i ∈ V := mem_insert_of_mem (by simpa using mem_image_of_mem g hi)
    obtain ⟨e,he,ie⟩ := in_verts_iff.mp (vj iv)
    rw [d.port_unique hi (mem_filter.mp (sub he)).1 ie] at he
    exact fun _ h => mem_verts_of_mem he (mem_insert_of_mem h)
  refine ⟨on 1 (by decide),on 2 (by decide),fun X hx dis => ?_⟩
  have ub : J \ B ⊆ insert (insert (g 1) (P 1)) (insert (insert (g 2) (P 2))
      (J.filter (g 0 ∈ ·))) := by
    intro e he
    obtain ⟨ej,eb⟩ := mem_sdiff.mp he
    have er := (mem_filter.mp (sub ej)).1
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp (fun h => eb (d.off (sub ej) h))
    simp only [top,mem_insert,mem_singleton] at xv
    rcases xv with rfl|rfl|rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ej,xe⟩))
    · exact mem_insert.mpr (Or.inl (d.port_unique (by decide) er xe))
    exact mem_insert_of_mem (mem_insert.mpr (Or.inl (d.port_unique (by decide) er xe)))
  have up := (card_le_card ub).trans (card_insert_le _ _)
  have := card_insert_le (insert (g 2) (P 2)) (J.filter (g 0 ∈ ·))
  have := card_sdiff_add_card_inter J (B)
  have low : Exterior.support (J ∩ B) ∪ X ⊆ verts J \ V := by
    intro x hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨e,he,xe⟩ := in_verts_iff.mp h
      obtain ⟨ej,eb⟩ := mem_inter.mp he
      exact mem_sdiff.mpr ⟨mem_verts_of_mem ej xe,disjoint_left.mp (d.exterior_cut eb) xe⟩
    exact mem_sdiff.mpr ⟨hx h,disjoint_left.mp dis h⟩
  have := card_le_card low
  have := card_sdiff_add_card_eq_card vj
  have := d.top_card
  have h := Exterior.rank_le (show J ∩ B ⊆ B from inter_subset_right) X
  unfold Exterior.weight at h
  omega

omit d in
def Bridge (N A : System α) (g : ℕ → α) (e : Finset α) : Prop :=
  e ∈ trimmed N A g ∧ g 0 ∈ e ∧
    ¬ Disjoint e (offPair N A g 1) ∧ ¬ Disjoint e (offPair N A g 2)

theorem failure (bad : ¬ ClassQ (Five.model N A g)) :
    ¬ ClassQ L ∨
    (∃ J ⊆ G, g 0 ∈ verts J ∧ P 1 ⊆ verts J ∧ P 2 ⊆ verts J ∧
      ∀ X ⊆ verts J, Disjoint X V →
        Exterior.rank B X ≤ ((J.filter (g 0 ∈ ·)).card : ℤ) + 1) ∨
    ∃ e f, Bridge N A g e ∧ Bridge N A g f ∧ e ≠ f := by
  by_cases cl : ClassQ L
  case neg => exact Or.inl cl
  right
  by_cases ok : ∀ J ⊆ G, V ⊆ verts J → J.card + 3 ≤ (verts J).card
  case neg =>
    push Not at ok
    obtain ⟨J,hj,vj,lg⟩ := ok
    exact Or.inl ⟨J,hj,vj (mem_insert_self _ _),d.lost_rank hj vj lg⟩
  right
  by_contra no
  have n12 : g 1 ≠ g 2 := pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  apply d.smaller bad
  apply mix_class (d.row_lift cl) d.top_card (fun _ he => d.row_linear (mem_filter.mp he).1)
    ok (show g 1 ∈ V by simp [top]) (show g 2 ∈ V by simp [top]) n12
  intro u hu yu v hv zv
  have eq1 := d.port_unique (by decide) (mem_filter.mp hu).1 yu
  have eq2 := d.port_unique (by decide) (mem_filter.mp hv).1 zv
  have dis : Disjoint u v := by
    rw [eq1,eq2,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun h => (mem_insert.mp h).elim n12 (fun h =>
      disjoint_left.mp (d.single d.two).2.1 h (d.point (by decide)).1),
      fun h => disjoint_left.mp (d.single d.one).2.1 h (d.point (by decide)).1,d.d12⟩
  have bridge : ∀ e ∈ G, ¬ Disjoint u e → ¬ Disjoint v e → ¬ Disjoint e V →
      Bridge N A g e := by
    intro e he ue ve ev
    have ny : g 1 ∉ e := fun ye => ve ((d.port_unique (by decide)
      (mem_filter.mp he).1 ye).trans eq1.symm ▸ dis.symm)
    have nz : g 2 ∉ e := fun ze => ue ((d.port_unique (by decide)
      (mem_filter.mp he).1 ze).trans eq2.symm ▸ dis)
    obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp ev
    have gx : g 0 ∈ e := by
      simp only [top,mem_insert,mem_singleton] at xv
      rcases xv with rfl|rfl|rfl
      · exact xe
      · exact (ny xe).elim
      exact (nz xe).elim
    rw [eq1,disjoint_insert_left] at ue
    rw [eq2,disjoint_insert_left] at ve
    exact ⟨he,gx,fun h => ue ⟨ny,h.symm⟩,fun h => ve ⟨nz,h.symm⟩⟩
  refine ⟨dis,?_⟩
  intro e he eu ev et f hf fu fv ft
  by_contra ne
  exact no ⟨e,f,bridge e he eu ev et,bridge f hf fu fv ft,ne⟩

end Diagram
end JSP621.Score.FiveFrame
