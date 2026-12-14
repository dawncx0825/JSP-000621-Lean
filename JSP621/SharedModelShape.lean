module
public import JSP621.SharedFrame
public import JSP621.FiveModelShape

/-! Shape and transfer for an ordinary fold with no assumption about deletions on the opposite row. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot fold model model_original low_row model_occ model_inj model_sub pair)
section
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
  {b : Occ α} {x : α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : SharedFrame N A g)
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
end

section
variable {α : Type*} [DecidableEq α] {N A K : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : SharedFrame N A g)
include a

theorem model_six : g 6 ∉ top g ∧ g 6 ∉ verts R := by
  constructor
  · simp only [top,mem_insert,mem_singleton]
    rintro (h|h|h) <;> exact (pair_ne a (by decide) (by decide) (by decide)) h
  intro hv
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact a.no_hub hu (original_mem (pair_ne a (by decide) (by decide) (by decide)) hx)

theorem model_bot : bot g ∉ R :=
  fun h => (model_six a).2 (mem_verts_of_mem h (mem_insert_self _ _))

theorem model_miss (sub : K ⊆ M) (miss : bot g ∉ K) : g 6 ∉ verts K := by
  intro hv
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp hv
  have m := sub he
  simp only [model,mem_insert] at m
  rcases m with rfl|rfl|m
  · exact (model_six a).1 hx
  · exact miss he
  exact (model_six a).2 (mem_verts_of_mem m hx)
theorem model_top : top g ∉ insert (bot g) R := by
  intro hm
  rcases mem_insert.mp hm with h | h
  · exact (model_six a).1 (h.symm ▸ (show g 6 ∈ bot g from mem_insert_self _ _))
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  have en := (mem_sdiff.mp he).1
  have no := (mem_sdiff.mp he).2
  have diff : ∀ f ∈ A, ∀ i ∈ e, i ∈ f → ∀ j ∈ e, j ∈ f → i = j :=
    fun _ hf _ ie iv _ je jv => card_le_one.mp
      (a.lin.linear _ en _ (a.sub hf) (fun eq => no (eq.symm ▸ hf))) _
      (mem_inter.mpr ⟨ie,iv⟩) _ (mem_inter.mpr ⟨je,jv⟩)
  have in_e : ∀ i ∈ ({1,2} : Finset ℕ), g i ∈ e := by
    intro i hi
    have ne : g i ≠ g 0 := by
      rcases mem_insert.mp hi with rfl|h
      · exact pair_ne a (by decide) (by decide) (by decide)
      rw [mem_singleton.mp h]
      exact pair_ne a (by decide) (by decide) (by decide)
    apply original_mem (y := g 3) ne
    rw [eq]
    exact mem_insert_of_mem (by simpa using mem_image_of_mem g hi)
  rcases model_original (g := g) (e := e) (by change g 0 ∈ e.image (send (g 0) (g 3));rw [eq];exact mem_insert_self _ _) with h0|h3
  · have f := a.label.edge (show {6,0,1} ∈ five by decide)
    exact (pair_ne a (by decide) (by decide) (by decide)) (diff _ f _ h0
      (mem_image_of_mem _ (by decide)) _ (in_e 1 (by decide)) (mem_image_of_mem _ (by decide)))
  have f := a.label.edge (show {6,2,3} ∈ five by decide)
  exact (pair_ne a (by decide) (by decide) (by decide)) (diff _ f _ h3
    (mem_image_of_mem _ (by decide)) _ (in_e 2 (by decide)) (mem_image_of_mem _ (by decide)))
end

section
variable {α : Type*} [DecidableEq α] {N A K : System α} {g : ℕ → α} {w u v : α} {b : Occ α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "V" => insert (g 0) (insert (g 1) (Singleton.singleton (g 2) : Finset α))
local notation "L" => insert (g 6) (insert (g 4) (Singleton.singleton (g 5) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
variable (a : SharedFrame N A g) (hw : w ∉ verts A)
include a hw

theorem pair_load : (∀ i ∈ V, deg M i ≤ 2) ∧ (∀ i ∈ L, deg M i ≤ 2) ∧
    deg M (g 6) ≤ 1 ∧ deg M (g 3) ≤ 1 ∧
    (∀ e ∈ M, g 0 ∈ e → e = V ∨ e = Q) ∧ w ∉ V := by
  have one : ∀ i ∈ seven, deg D (g i) ≤ 1 := by
    intro i hi
    by_cases ir : i ∈ rim
    · exact (E757.deg_mono (del_subset _ _) _).trans (a.arm_deg ir).le
    have s : i = 6 := by
      have : seven \ rim = {6} := by decide
      exact mem_singleton.mp (this ▸ mem_sdiff.mpr ⟨hi,ir⟩)
    subst i
    have h : (D).filter (g 6 ∈ ·) = ∅ := eq_empty_of_forall_notMem fun _ he =>
      a.no_hub (mem_filter.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2
    unfold deg
    rw [h,card_empty]
    decide
  have dis : ∀ i ∈ seven, ∀ j ∈ seven, g i = g j ↔ i = j :=
    fun _ hi _ hj => ⟨a.inj hi hj,congrArg g⟩
  have vin : ∀ i ∈ seven, g i ∈ V ↔ i ∈ ({0,1,2} : Finset ℕ) := by
    intro i hi
    simp only [mem_insert,mem_singleton,dis i hi 0 (by decide),dis i hi 1 (by decide),
      dis i hi 2 (by decide)]
  have lin : ∀ i ∈ seven, g i ∈ L ↔ i ∈ ({6,4,5} : Finset ℕ) := by
    intro i hi
    simp only [mem_insert,mem_singleton,dis i hi 6 (by decide),dis i hi 4 (by decide),
      dis i hi 5 (by decide)]
  have qin : ∀ i ∈ seven, g i ∈ Q ↔ i ∈ ({3,0} : Finset ℕ) := by
    intro i hi
    have no : g i ≠ w := fun e => hw (e ▸ a.label.vertex
      (by rw [show verts five = seven by decide]; exact hi))
    simp only [mem_insert,mem_singleton,dis i hi 3 (by decide),dis i hi 0 (by decide),no,or_false]
  have z : ∀ e ∈ M, g 0 ∈ e → e = V ∨ e = Q := by
    intro e he ge
    simp only [pair,mem_insert] at he
    rcases he with rfl|rfl|rfl|he
    · exact Or.inl rfl
    · exact (absurd ((lin 0 (by decide)).mp ge) (by decide))
    · exact Or.inr rfl
    exact (disjoint_left.mp (mem_filter.mp he).2 ge (by simp)).elim
  have three : deg M (g 3) ≤ 1 := by
    have s : (M).filter (g 3 ∈ ·) ⊆ {Q} := by
      intro e he
      obtain ⟨he,ge⟩ := mem_filter.mp he
      simp only [pair,mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact absurd ((vin 3 (by decide)).mp ge) (by decide)
      · exact absurd ((lin 3 (by decide)).mp ge) (by decide)
      · simp
      exact (disjoint_left.mp (mem_filter.mp he).2 ge (by simp)).elim
    exact (card_le_card s).trans (card_singleton _).le
  have six : deg M (g 6) ≤ 1 := by
    have s : (M).filter (g 6 ∈ ·) ⊆ {L} := by
      intro e he
      obtain ⟨he,ge⟩ := mem_filter.mp he
      simp only [pair,mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact absurd ((vin 6 (by decide)).mp ge) (by decide)
      · simp
      · exact absurd ((qin 6 (by decide)).mp ge) (by decide)
      exact (a.no_hub (mem_filter.mp he).1 ge).elim
    exact (card_le_card s).trans (card_singleton _).le
  have small : ∀ i ∈ seven, i ≠ 0 → i ≠ 3 → deg M (g i) ≤ 2 := by
    intro i hi i0 i3
    have nq : g i ∉ Q := fun h => by simpa [i3,i0] using (qin _ hi).mp h
    have alt : g i ∉ V ∨ g i ∉ L := by
      rw [vin i hi,lin i hi]
      by_contra! no
      exact disjoint_left.mp (by decide : Disjoint ({0,1,2} : Finset ℕ) {6,4,5}) no.1 no.2
    have sub : ∃ e, (M).filter (g i ∈ ·) ⊆ insert e ((D).filter (g i ∈ ·)) := by
      rcases alt with nv|nl
      · refine ⟨L,fun j hj => ?_⟩
        simp only [mem_filter,pair,mem_insert] at hj ⊢
        grind only
      refine ⟨V,fun j hj => ?_⟩
      simp only [mem_filter,pair,mem_insert] at hj ⊢
      grind only
    obtain ⟨e,s⟩ := sub
    exact ((card_le_card s).trans (card_insert_le _ _)).trans (Nat.add_le_add_right (one _ hi) 1)
  refine ⟨?_,?_,six,three,z,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · have sub : (M).filter (g 0 ∈ ·) ⊆ {V,Q} := by
        intro e he
        simpa using z _ (mem_filter.mp he).1 (mem_filter.mp he).2
      exact ((card_le_card sub).trans (card_insert_le _ _)).trans (by simp)
    · exact small _ (by decide) (by decide) (by decide)
    exact small _ (by decide) (by decide) (by decide)
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact small _ (by decide) (by decide) (by decide)
  intro hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl <;> exact hw (a.label.vertex (by decide))
end

end JSP621.Score.SharedFrame
