module
public import JSP621.FiveModelShape
public import JSP621.FivePairSum

/-! Components missing both replacement rows have their original
labels and see only deleted old edges. The fold map embeds the entire
union of their exterior links, so the strict slot bound applies. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : FiveFrame N A g)
include a

theorem model_side (cs : C ⊆ M) (no : ¬ (verts C ∩ (top g ∪ bot g)).Nonempty) :
    C ⊆ N \ A ∧ Disjoint (verts C) (verts A) := by
  have avoid : ∀ x ∈ verts C, x ∉ top g ∪ bot g :=
    fun _ hx h => no ⟨_,mem_inter.mpr ⟨hx,h⟩⟩
  have cr : C ⊆ R := by
    intro e he
    have m := cs he
    simp only [model,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [top])).elim
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [bot])).elim
    exact m
  refine ⟨fun _ he => original_edge (cr he) (fun hv =>
    avoid _ (mem_verts_of_mem he hv) (by simp [top])),disjoint_left.mpr ?_⟩
  intro x xc xa
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by
    rw [a.label.support];exact xa)
  have ne : i ≠ 3 := by
    rintro rfl
    have xv := verts_mono cr xc
    have hx := mem_verts_of_deg_pos (show 0 < deg (N \ A) (g 0) by
      rw [a.arm_deg (by decide)];decide)
    rw [support hx (pair_ne a (by decide) (by decide) (by decide))] at xv
    exact (mem_erase.mp xv).1 rfl
  have im : i ∈ ({0,1,2} ∪ {6,4,5} : Finset ℕ) :=
    (show (verts five).erase 3 ⊆ ({0,1,2} ∪ {6,4,5} : Finset ℕ) by decide) (mem_erase.mpr ⟨ne,hi⟩)
  apply avoid _ xc
  simpa only [top,bot,image_union,image_insert,image_singleton] using mem_image_of_mem g im

theorem model_proper (cs : C ⊆ N \ A) : C ⊂ N := by
  have ed := a.label.edge (show {6,0,1} ∈ five by decide)
  exact ⟨cs.trans sdiff_subset,fun h => (mem_sdiff.mp (cs (h (a.sub ed)))).2 ed⟩

theorem model_link (kc : C ∈ comps K) (dis : Disjoint (verts C) (verts A))
    {e : Finset α} (he : e ∈ links N C) :
    e ∈ N \ A ∧ e.image (fold g) ∈ R \ K := by
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨xe,xc⟩ := mem_inter.mp hx
  have xa := disjoint_left.mp dis xc
  have en : e ∈ N \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h => xa (mem_verts_of_mem h xe)⟩
  have ne : x ≠ g 3 := fun eq => xa (eq.symm ▸ a.label.vertex (by decide))
  have xv : x ∈ e.image (fold g) := mem_image.mpr ⟨x,xe,ite_eq_right ne⟩
  refine ⟨en,mem_sdiff.mpr ⟨mem_image_of_mem _ en,fun ek => ?_⟩⟩
  have ec := (isClosedIn_of_mem_comps kc).2 _ ek (not_disjoint_iff.mpr ⟨x,xv,xc⟩)
  have eq : e.image (fold g) = e := by
    have fix : ∀ y ∈ e, fold g y = id y := by
      intro y hy
      apply ite_eq_right
      intro eq
      have hm : g 0 ∈ e.image (fold g) := mem_image.mpr ⟨y,hy,ite_eq_left eq⟩
      exact disjoint_left.mp dis (mem_verts_of_mem ec hm) (a.label.vertex (by decide))
    exact (image_congr fix).trans image_id
  exact (mem_sdiff.mp he).2 (eq ▸ ec)

theorem model_pos (cl : ClassQ M) (kc : C ∈ comps K) (dis : Disjoint (verts C) (verts A)) :
    (incidences N C).card ≤ (positions (R \ K) (verts C)).card := by
  have see : ∀ p ∈ incidences N C, p.1 ∈ N \ A ∧ p.1.image (fold g) ∈ R \ K := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    exact model_link a kc dis (mem_filter.mpr ⟨he,p.2,hx⟩)
  apply card_le_card_of_injOn (fun p => ⟨p.1.image (fold g),p.2⟩)
  · intro p hp
    obtain ⟨xe,xc⟩ := mem_inter.mp (mem_sigma.mp (show p ∈ incidences N C from hp)).2
    have ne : p.2 ≠ g 3 := fun eq =>
      disjoint_left.mp dis xc (eq.symm ▸ a.label.vertex (by decide))
    exact mem_sigma.mpr ⟨(see p hp).2,mem_inter.mpr
      ⟨mem_image.mpr ⟨p.2,xe,ite_eq_right ne⟩,xc⟩⟩
  rintro ⟨e,x⟩ hp ⟨f,y⟩ hq eq
  have eqe : e = f := model_inj (model_old_linear a) (cl.sub model_sub).1.1
    (see _ hp).1 (see _ hq).1 (congrArg Sigma.fst eq)
  have eqx : x = y := congrArg (fun p : Σ _ : Finset α, α => p.2) eq
  rw [eqe,eqx]

theorem model_slots (cl : ClassQ M) (sub : K ⊆ M)
    (P : Finset (System α)) (cp : P ⊆ comps K)
    (no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty)
    (c : System α → ℕ) (slots : ∀ C ∈ P, Slots N C (c C)) :
    (∑ C ∈ P, c C) ≤ (R \ K).card - 1 := by
  rcases P.eq_empty_or_nonempty with pe|ne
  · rw [pe,sum_empty]
    exact Nat.zero_le _
  have side : ∀ C ∈ P, C ⊆ N \ A ∧ Disjoint (verts C) (verts A) := fun _ hc =>
    model_side a ((isClosedIn_of_mem_comps (cp hc)).1.trans sub) (no _ hc)
  have strict := strict_matching a.co
    (fun _ he => card_pos.mp (by rw [a.lin.card3 _ he];decide)) a.crit _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (cp hc),model_proper a (side _ hc).1⟩)
    (fun _ hc _ hb => disjoint_verts_of_comps (cp hc) (cp hb))
    (fun _ hc => (slots _ hc).capacity)
  have see : ∀ e ∈ P.biUnion (links N), e ∈ N \ A ∧ e.image (fold g) ∈ R \ K := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    exact model_link a (cp hc) (side C hc).2 ec
  have bound : (P.biUnion (links N)).card ≤ (R \ K).card := by
    exact card_le_card_of_injOn (image (fold g)) (fun e he => (see e he).2)
      (fun _ he _ hf => model_inj (model_old_linear a) (cl.sub model_sub).1.1
        (see _ he).1 (see _ hf).1)
  omega

end JSP621.Score.Five
