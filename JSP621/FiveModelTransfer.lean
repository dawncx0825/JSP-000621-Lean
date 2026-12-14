module
public import JSP621.FiveModelLift
public import JSP621.FivePairFee

/-! The two rows of the ordinary replacement are invisible to blocks
whose interiors avoid the identified vertex. Away from the five-copy,
incidences of the original graph inject into the retained and discarded
incidences of the replacement. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
  {b : Occ α} {x : α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g

theorem model_sub : R ⊆ M := fun _ he => mem_insert_of_mem (mem_insert_of_mem he)

variable (a : FiveFrame N A g)
include a

theorem model_low (hx : x ∈ verts A) (ne : x ≠ g 0) : deg R x ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,xe⟩ := mem_filter.mp he
  obtain ⟨hf,xf⟩ := mem_filter.mp hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  have eq := card_le_one.mp (low_at a hx) _ (mem_filter.mpr ⟨hu,original_mem ne xe⟩) _
    (mem_filter.mpr ⟨hv,original_mem ne xf⟩)
  rw [eq]

theorem model_load : deg M (g 6) ≤ 1 ∧
    ∀ x ∈ top g ∪ bot g, x ∈ verts A ∧ (x ≠ g 0 → deg M x ≤ 2) := by
  have dt : Disjoint (top g) (bot g) := by
    apply disjoint_left.mpr
    intro x ht hb
    simp only [top,bot,mem_insert,mem_singleton] at ht hb
    rcases ht with rfl|rfl|rfl <;> rcases hb with h|h|h <;>
      exact (pair_ne a (by decide) (by decide) (by decide)) h
  constructor
  · have sub : (M).filter (g 6 ∈ ·) ⊆ {bot g} := by
      intro e he
      obtain ⟨he,ge⟩ := mem_filter.mp he
      simp only [model,mem_insert] at he
      rcases he with rfl|rfl|he
      · exact (disjoint_left.mp dt ge (mem_insert_self _ _)).elim
      · exact mem_singleton_self _
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      exact (a.no_hub hu (original_mem (pair_ne a (by decide) (by decide) (by decide)) ge)).elim
    exact (card_le_card sub).trans (card_singleton _).le
  intro x hx
  have xa : x ∈ verts A := by
    rw [← a.label.support]
    have sub : ({0,1,2} ∪ {6,4,5} : Finset ℕ) ⊆ verts five := by decide
    apply image_mono g sub
    simpa only [top,bot,image_union,image_insert,image_singleton] using hx
  refine ⟨xa,fun ne => ?_⟩
  have alt : x ∉ top g ∨ x ∉ bot g := or_iff_not_imp_left.mpr fun h =>
    disjoint_left.mp dt (not_not.mp h)
  have sub : ∃ e, (M).filter (x ∈ ·) ⊆ insert e ((R).filter (x ∈ ·)) := by
    rcases alt with nv|nl
    · refine ⟨bot g,fun j hj => ?_⟩
      simp only [mem_filter,model,mem_insert] at hj ⊢
      grind only
    refine ⟨top g,fun j hj => ?_⟩
    simp only [mem_filter,model,mem_insert] at hj ⊢
    grind only
  obtain ⟨e,s⟩ := sub
  exact ((card_le_card s).trans (card_insert_le _ _)).trans
    (Nat.add_le_add_right (model_low a xa ne) 1)

theorem model_old (cs : C ⊆ M) (vb : Valid C C b) (no : g 0 ∉ b.2) :
    b.1 ⊆ R := by
  obtain ⟨six,low⟩ := model_load a
  have bs := vb.1.trans cs
  have load : ∀ x ∈ top g ∪ bot g, deg b.1 x ≤ 2 := by
    intro x hx
    by_cases nx : x ≠ g 0
    · exact (E757.deg_mono bs _).trans ((low _ hx).2 nx)
    obtain rfl := not_not.mp nx
    by_cases xv : g 0 ∈ verts b.1
    · exact le_trans (vb.end_one (mem_sdiff.mpr ⟨xv,no⟩)) (by decide)
    have h : b.1.filter (g 0 ∈ ·) = ∅ := eq_empty_of_forall_notMem fun e he =>
      xv (mem_verts_of_mem (mem_filter.mp he).1 (mem_filter.mp he).2)
    simp [deg,h]
  intro e he
  have m := bs he
  simp only [model,mem_insert] at m
  rcases m with rfl|rfl|m
  · exact (no (low_row vb he (fun x hx => load x (mem_union_left _ hx))
      _ (mem_insert_self _ _)).1).elim
  · have := (low_row vb he (fun x hx => load x (mem_union_right _ hx))
      _ (mem_insert_self _ _)).2.trans ((E757.deg_mono bs _).trans six)
    omega
  exact m

theorem model_old_linear : IsL3 (N \ A) :=
  ⟨fun _ he => a.lin.card3 _ (mem_sdiff.mp he).1,
    fun _ he _ hf => a.lin.linear _ (mem_sdiff.mp he).1 _ (mem_sdiff.mp hf).1⟩

theorem model_back (cl : ClassQ M) (sub : K ⊆ M) (kc : C ∈ comps K)
    (vb : Valid C C b) (no : g 0 ∉ b.2) :
    ∃ D, Valid N N (D,b.2) ∧
       (positions (N \ D) b.2).card ≤
         (positions (C \ b.1) b.2).card + (positions (R \ K) b.2).card := by
  have old := model_old a ((isClosedIn_of_mem_comps kc).1.trans sub) vb no
  have hx := mem_verts_of_deg_pos (show 0 < deg (N \ A) (g 0) by
    rw [a.arm_deg (by decide)];decide)
  have hr := (cl.sub model_sub).1.1
  obtain ⟨D,vd,back⟩ := model_occ (model_old_linear a) hr hx
    (pair_ne a (by decide) (by decide) (by decide))
    (a := b) ⟨old,old,vb.2.2⟩ no
  have ds : D ⊆ N := vd.1.trans sdiff_subset
  have away : Disjoint b.2 (verts A) := by
    apply disjoint_left.mpr
    intro x xb xa
    have lo := low_at a xa
    have hi := vd.degree xb
    omega
  have ext : ∀ p ∈ positions (N \ D) b.2, p.1 ∈ N \ A := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h =>
      disjoint_left.mp away (mem_inter.mp hx).2 (mem_verts_of_mem h (mem_inter.mp hx).1)⟩
  refine ⟨D,⟨ds,ds,vd.2.2⟩,le_trans ?_ (card_union_le _ _)⟩
  apply card_le_card_of_injOn (fun p => ⟨p.1.image (fold g),p.2⟩)
  · intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp (show p ∈ positions (N \ D) b.2 from hp)
    obtain ⟨xe,xb⟩ := mem_inter.mp hx
    have ne : p.2 ≠ g 3 := fun eq =>
      disjoint_left.mp away xb (eq.symm ▸ a.label.vertex (by decide))
    have hit : p.2 ∈ p.1.image (fold g) := mem_image.mpr ⟨p.2,xe,ite_eq_right ne⟩
    change _ ∈ positions (C \ b.1) b.2 ∪ positions (R \ K) b.2
    by_cases k : p.1.image (fold g) ∈ K
    · have sc := (isClosedIn_of_mem_comps kc).2 _ k
        (not_disjoint_iff.mpr ⟨_,hit,vb.support xb⟩)
      exact mem_union_left _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨sc,fun h =>
        (mem_sdiff.mp he).2 (back _ (ext _ hp) h)⟩,mem_inter.mpr ⟨hit,xb⟩⟩)
    exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ (ext _ hp),k⟩,
      mem_inter.mpr ⟨hit,xb⟩⟩)
  rintro ⟨e,x⟩ hp ⟨f,y⟩ hq eq
  have eqe : e = f := model_inj (model_old_linear a) hr (ext _ hp) (ext _ hq)
    (congrArg Sigma.fst eq)
  have eqx : x = y := congrArg (fun p : Σ _ : Finset α, α => p.2) eq
  rw [eqe,eqx]

theorem model_transfer (cl : ClassQ M) (rob : Robust N) (sub : K ⊆ M)
    (kc : C ∈ comps K) (vb : Valid C C b) (no : g 0 ∉ b.2) (pos : 0 < score C b.1 b.2) :
    score C b.1 b.2 + 1 ≤ (positions (R \ K) b.2).card := by
  obtain ⟨D,vd,le⟩ := model_back a cl sub kc vb no
  have r : 3 ≤ (positions (N \ D) b.2).card := rob _ vd
  unfold score at *
  omega

end JSP621.Score.Five
