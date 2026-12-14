module
public import JSP621.SharedModelShape
public import JSP621.RimBoard

/-! Shared-arm folds have no double arms. Peeling the lower row and then its two arms gives precisely the rank, grid and exterior witness alternatives. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot model model_original)
section
open FiveFrame (offPair trimmed stem peel two_pairs_failure Cross cross_of_intersections)
open FiveFrame.Diagram (Bridge)
variable {α : Type*} [DecidableEq α] {N A J : System α} {g : ℕ → α}
  {e f : Finset α} {i : ℕ} {x : α}

structure Diagram (N A : System α) (g : ℕ → α) : Prop extends SharedFrame N A g where
  d03 : Disjoint (offPair N A g 0) (offPair N A g 3)
  d12 : Disjoint (offPair N A g 1) (offPair N A g 2)

namespace Diagram
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "G" => trimmed N A g
local notation "L" => stem N A g
local notation "P" => offPair N A g
local notation "V" => top g
local notation "B" => del N (verts A)
variable (d : Diagram N A g)
include d

theorem disjoint_rows : Disjoint V (bot g) := by
  apply disjoint_left.mpr
  intro x ht hb
  simp only [top,bot,mem_insert,mem_singleton] at ht hb
  rcases ht with rfl|rfl|rfl <;> rcases hb with h|h|h <;>
    exact (pair_ne d.toSharedFrame (by decide) (by decide) (by decide)) h

theorem identified : Leaves (N \ A) (g 0) (g 3) := by
  refine ⟨d.arm_deg (by decide),d.arm_deg (by decide),?_⟩
  intro u hu zu v hv zv
  obtain ⟨_,dis,arm⟩ := d.single (by decide : 0 ∈ rim)
  have sh := (d.arm (i:=0) (by decide)).unique ⟨hu,zu⟩ ⟨arm,mem_insert_self _ _⟩
  have no : g 0 ∉ v := by
    intro hit
    have eq := (d.arm (i:=0) (by decide)).unique ⟨hv,hit⟩ ⟨arm,mem_insert_self _ _⟩
    rw [eq] at zv
    exact disjoint_left.mp dis ((mem_insert.mp zv).resolve_left
      (pair_ne d.toSharedFrame (by decide) (by decide) (by decide))) (d.point (by decide)).1
  rw [sh]
  apply disjoint_left.mpr
  intro x hx xv
  have xp := (mem_insert.mp hx).resolve_left (fun eq => no (eq ▸ xv))
  apply disjoint_left.mp d.d03 xp
  rw [d.external (by decide : 3 ∈ rim) hv zv] at xv
  exact (mem_insert.mp xv).resolve_left (fun eq =>
    disjoint_left.mp dis xp (eq.symm ▸ (d.point (by decide)).1))

theorem port_unique (hi : i ∈ ({1,2} : Finset ℕ)) (he : e ∈ R) (ie : g i ∈ e) :
    e = insert (g i) (P i) := by
  have ir : i ∈ rim := (show ({1,2} : Finset ℕ) ⊆ rim by decide) hi
  have grp : i ∈ rim := by
    rcases mem_insert.mp hi with rfl|h
    · exact (by decide : 1 ∈ rim)
    rw [mem_singleton.mp h];exact (by decide : 2 ∈ rim)
  have ne : g i ≠ g 0 ∧ g i ≠ g 3 := by
    rcases mem_insert.mp hi with rfl|h
    · constructor <;> exact pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
    rw [mem_singleton.mp h]
    constructor <;> exact pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨_,dis,arm⟩ := d.single grp
  have eq := (d.arm ir).unique ⟨hu,original_mem ne.1 ie⟩ ⟨arm,mem_insert_self _ _⟩
  rw [eq,image_insert]
  have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
  rw [(image_congr fix).trans image_id,show send _ _ (g i) = g i from ite_eq_right ne.2]

theorem row_sub : V ∪ bot g ⊆ verts A := fun _ hx => ((model_load d.toSharedFrame).2 _ hx).1

theorem row_linear (he : e ∈ R) : (e ∩ V).card ≤ 1 := by
  by_cases h : ∃ i ∈ ({1,2} : Finset ℕ), g i ∈ e
  · obtain ⟨i,hi,h⟩ := h
    have grp : i ∈ rim := by
      rcases mem_insert.mp hi with rfl|h
      · exact (by decide : 1 ∈ rim)
      rw [mem_singleton.mp h];exact (by decide : 2 ∈ rim)
    rw [d.port_unique hi he h]
    have sub : insert (g i) (P i) ∩ V ⊆ {g i} := by
      intro v hv
      obtain ⟨hm,hv⟩ := mem_inter.mp hv
      exact mem_singleton.mpr ((mem_insert.mp hm).resolve_right fun hp =>
        disjoint_left.mp (d.single grp).2.1 hp (d.row_sub (mem_union_left _ hv)))
    exact (card_le_card sub).trans (card_singleton _).le
  have sub : e ∩ V ⊆ {g 0} := by
    intro x hx
    obtain ⟨xe,xv⟩ := mem_inter.mp hx
    rcases mem_insert.mp xv with rfl|m
    · exact mem_singleton_self _
    rcases mem_insert.mp m with rfl|m
    · exact (h ⟨1,by decide,xe⟩).elim
    exact (h ⟨2,by decide,mem_singleton.mp m ▸ xe⟩).elim
  exact (card_le_card sub).trans (card_singleton _).le

theorem linear : IsL3 (insert V R) := by
  have lin := d.identified.linear (model_old_linear d.toSharedFrame)
  have p : g 0 ≠ g 1 := pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
  have q : g 0 ≠ g 2 := pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
  have r : g 1 ≠ g 2 := pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
  exact IsL3_insert lin (by simp [top,p,q,r]) (fun _ he => d.row_linear he)

theorem smaller (bad : ¬ ClassQ (model N A g)) : ¬ ClassQ (insert V G) := by
  intro cl
  have sub : insert V G ⊆ insert V R := insert_subset_insert _ (del_subset _ _)
  have hv := peel d.linear sub cl (by
    intro e he no
    have er := (mem_insert.mp he).resolve_left fun h => no (h.symm ▸ mem_insert_self _ _)
    have nd : ¬ Disjoint e (bot g) := fun h => no (mem_insert_of_mem (mem_filter.mpr ⟨er,h⟩))
    obtain ⟨x,xe,xb⟩ := not_disjoint_iff.mp nd
    have xa := d.row_sub (mem_union_right _ xb)
    have ne : x ≠ g 0 := fun h => disjoint_right.mp d.disjoint_rows xb (h.symm ▸ mem_insert_self _ _)
    refine ⟨x,xe,fun f hf xf => ?_⟩
    rcases mem_insert.mp hf with rfl|hf
    · exact (disjoint_left.mp d.disjoint_rows xf xb).elim
    exact card_le_one.mp (model_low d.toSharedFrame xa ne) _ (mem_filter.mpr ⟨hf,xf⟩) _
      (mem_filter.mpr ⟨er,xe⟩))
  have fresh : g 6 ∉ verts (insert V R) := by
    rw [verts_insert,mem_union]
    exact not_or.mpr (model_six d.toSharedFrame)
  have botA : bot g ∈ A := by
    simpa only [bot,image_insert,image_singleton] using d.label.edge (show {6,4,5} ∈ five by decide)
  have low : ∀ e ∈ insert V R, (e ∩ bot g).card ≤ 1 := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · rw [disjoint_iff_inter_eq_empty.mp d.disjoint_rows,card_empty]; decide
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have sub : u.image (send (g 0) (g 3)) ∩ bot g ⊆ u ∩ bot g := by
      intro x hx
      obtain ⟨xm,xb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨original_mem (fun eq : x = g 0 => disjoint_right.mp d.disjoint_rows xb
        (eq.symm ▸ mem_insert_self _ _)) xm,xb⟩
    exact (card_le_card sub).trans (d.lin.linear _ (mem_sdiff.mp hu).1 _ (d.sub botA)
      (fun eq => (mem_sdiff.mp hu).2 (eq.symm ▸ botA)))
  apply bad
  rw [Five.model,insert_comm]
  exact hv.add_leaf fresh (mem_insert_self _ _) (d.lin.card3 _ (d.sub botA)) low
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
  have n12 : g 1 ≠ g 2 := pair_ne d.toSharedFrame (by decide) (by decide) (by decide)
  apply d.smaller bad
  apply mix_class (d.row_lift cl) d.top_card (fun _ he => d.row_linear (mem_filter.mp he).1)
    ok (show g 1 ∈ V by simp [top]) (show g 2 ∈ V by simp [top]) n12
  intro u hu yu v hv zv
  have eq1 := d.port_unique (by decide) (mem_filter.mp hu).1 yu
  have eq2 := d.port_unique (by decide) (mem_filter.mp hv).1 zv
  have dis : Disjoint u v := by
    rw [eq1,eq2,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun h => (mem_insert.mp h).elim n12 (fun h =>
      disjoint_left.mp (d.single (by decide : 2 ∈ rim)).2.1 h (d.point (by decide)).1),
      fun h => disjoint_left.mp (d.single (by decide : 1 ∈ rim)).2.1 h (d.point (by decide)).1,d.d12⟩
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
theorem single_z {u : Finset α} (hu : u ∈ N \ A) (hi : i ∈ rim)
    (iu : g i ∈ u) (iz : i = 0 ∨ i = 3) :
    u.image (send (g 0) (g 3)) = insert (g 0) (P i) := by
  obtain ⟨_,dis,arm⟩ := d.single hi
  have eq := (d.arm (hi)).unique
    ⟨hu,iu⟩ ⟨arm,mem_insert_self _ _⟩
  rw [eq,image_insert]
  have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
  rw [(image_congr fix).trans image_id]
  rcases iz with rfl|rfl
  · rw [show send _ _ (g 0) = g 0 from ite_eq_right d.identified.ne]
  rw [show send _ _ (g 3) = g 0 from ite_eq_left rfl]

theorem stem_sub (he : e ∈ L) (no : g 0 ∉ e) : e ∈ B := by
  obtain ⟨hg,dis⟩ := mem_filter.mp he
  apply d.off hg
  apply disjoint_left.mpr
  intro x xe xv
  exact (mem_insert.mp xv).elim (fun eq => no (eq ▸ xe)) (disjoint_left.mp dis xe)

theorem pairs_out (I : Finset ℕ) : Disjoint (I.biUnion P) V := by
  apply disjoint_left.mpr
  intro x hx xv
  obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
  exact (mem_sdiff.mp xi).2 (d.row_sub (mem_union_left _ xv))
open Exterior
theorem z_pair (he : e ∈ G) (ze : g 0 ∈ e) :
    e = insert (g 0) (P 0) ∨ e = insert (g 0) (P 3) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  rcases model_original ze with zu|zu
  · exact Or.inl (d.single_z hu (by decide : 0 ∈ rim) zu (Or.inl rfl))
  exact Or.inr (d.single_z hu (by decide : 3 ∈ rim) zu (Or.inr rfl))

theorem stem_failure (bad : ¬ ClassQ L) :
    rank B (P 0 ∪ P 3) ≤ 2 ∨ ∃ W ⊆ B, Realized W (P 0) (P 3) := by
  have sub : L ⊆ R := (del_subset _ _).trans (del_subset _ _)
  have lin := d.identified.linear (model_old_linear d.toSharedFrame)
  have li : IsL3 L := ⟨fun _ h => lin.card3 _ (sub h),
    fun _ h _ k => lin.linear _ (sub h) _ (sub k)⟩
  have za := (d.point (i := 0) (by decide)).1
  have fresh : g 0 ∉ verts B := fun h => disjoint_left.mp (disjoint_verts_del _ _) h za
  apply two_pairs_failure d.exterior_class fresh (fun h => (mem_sdiff.mp h).2 za)
    (fun h => (mem_sdiff.mp h).2 za) (d.single (by decide : 0 ∈ rim)).1 (d.single (by decide : 3 ∈ rim)).1 li _ bad
  intro e he
  by_cases ze : g 0 ∈ e
  · rw [mem_insert,mem_insert]
    exact (d.z_pair (mem_filter.mp he).1 ze).imp_right Or.inl
  exact mem_insert_of_mem (mem_insert_of_mem (d.stem_sub he ze))
theorem partition (he : Bridge N A g e) (hf : Bridge N A g f) (ne : e ≠ f) :
    Cross (P 0) (P 3) (P 1) (P 2) := by
  have hit : ∀ i, Bridge N A g (insert (g 0) (P i)) →
      ¬ Disjoint (P i) (P 1) ∧ ¬ Disjoint (P i) (P 2) := by
    intro i h
    have za := (d.point (i := 0) (by decide)).1
    exact ⟨fun p => h.2.2.1 (disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 za,p⟩),
      fun p => h.2.2.2 (disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 za,p⟩)⟩
  have both : Bridge N A g (insert (g 0) (P 0)) ∧ Bridge N A g (insert (g 0) (P 3)) := by
    rcases d.z_pair he.1 he.2.1 with rfl|rfl <;>
      rcases d.z_pair hf.1 hf.2.1 with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨he,hf⟩
    · exact ⟨hf,he⟩
    exact (ne rfl).elim
  exact cross_of_intersections d.d03 d.d12 (d.single (by decide : 0 ∈ rim)).1 (d.single (by decide : 3 ∈ rim)).1
    (d.single (by decide : 1 ∈ rim)).1 (d.single (by decide : 2 ∈ rim)).1
    (hit 0 both.1).1 (hit 0 both.1).2 (hit 3 both.2).1 (hit 3 both.2).2

theorem row_failure (sub : J ⊆ G) (zj : g 0 ∈ verts J)
    (p1 : P 1 ⊆ verts J) (p2 : P 2 ⊆ verts J)
    (gap : ∀ X ⊆ verts J, Disjoint X V →
       rank B X ≤ ((J.filter (g 0 ∈ ·)).card : ℤ) + 1) :
    rank B (({0,1,2} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({1,2,3} : Finset ℕ).biUnion P) ≤ 2 ∨
    rank B (({0,1,2,3} : Finset ℕ).biUnion P) ≤ 3 := by
  let Z := J.filter (g 0 ∈ ·)
  let E := insert (g 0) (P 0)
  let F := insert (g 0) (P 3)
  have sz : Z ⊆ {E,F} := by
    intro e he
    rw [mem_insert,mem_singleton]
    exact d.z_pair (sub (mem_filter.mp he).1) (mem_filter.mp he).2
  have er : E ∈ Z → P 0 ⊆ verts J := fun h _ hx =>
    mem_verts_of_mem (mem_filter.mp h).1 (mem_insert_of_mem hx)
  have fr : F ∈ Z → P 3 ⊆ verts J := fun h _ hx =>
    mem_verts_of_mem (mem_filter.mp h).1 (mem_insert_of_mem hx)
  have low : ∀ I : Finset ℕ, (∀ i ∈ I, P i ⊆ verts J) →
      rank B (I.biUnion P) ≤ (Z.card : ℤ) + 1 := by
    intro I h
    exact gap _ (biUnion_subset_iff_forall_subset.mpr h) (d.pairs_out _)
  by_cases both : E ∈ Z ∧ F ∈ Z
  · right;right
    have lim := (card_le_card sz).trans card_le_two
    refine (low _ ?_).trans (by omega)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact er both.1
    · exact p1
    · exact p2
    exact fr both.2
  have one : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have u := sz he
    have v := sz hf
    simp only [mem_insert,mem_singleton] at u v
    grind only
  obtain ⟨e,he,ze⟩ := in_verts_iff.mp zj
  have ez : e ∈ Z := mem_filter.mpr ⟨he,ze⟩
  have u := sz ez
  rw [mem_insert,mem_singleton] at u
  rcases u with rfl|rfl
  · left
    refine (low _ ?_).trans (by omega)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact er ez
    · exact p1
    exact p2
  right;left
  refine (low _ ?_).trans (by omega)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact p1
  · exact p2
  exact fr ez

end Diagram

theorem failure (a : SharedFrame N A g)
    (d03 : Disjoint (offPair N A g 0) (offPair N A g 3))
    (d12 : Disjoint (offPair N A g 1) (offPair N A g 2))
    (bad : ¬ ClassQ (Five.model N A g)) :
    testColumns (del N (verts A)) (offPair N A g) 0 1 2 3 := by
  have d : Diagram N A g := ⟨a,d03,d12⟩
  rcases d.failure bad with low|⟨J,hj,zj,p1,p2,gap⟩|⟨e,f,he,hf,ne⟩
  · exact Or.inl (d.stem_failure low)
  · rcases d.row_failure hj zj p1 p2 gap with l|l|l
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr (Or.inl l))
    exact Or.inr (Or.inr (Or.inr (Or.inl l)))
  obtain ⟨u,v,w,z,e₀,e₃,e₁,e₂⟩ := d.partition he hf ne
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u,v,w,z,e₀,e₁,e₂,e₃⟩)))
end

end JSP621.Score.SharedFrame
