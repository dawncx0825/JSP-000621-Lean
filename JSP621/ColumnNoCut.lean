module
public import JSP621.ColumnCuts

/-! The two-deletion equality case in §14.2. Every surviving arm
requires two deleted exterior bridges, forcing all four arms to
survive. The same deleted triple would then meet four disjoint pairs. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Obstruction FiveFrame Five Exterior.Realized
variable {α : Type*} [DecidableEq α] {N A H W K C : System α} {g : ℕ → α}
  {i j : ℕ} {e f : Finset α} {x y r s w : α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => spoke N A g
local notation "I" => ({0,1,2,3} : Finset ℕ)
local notation "U" => ends N A g

private theorem component {u : α} (he : e ∈ K) (ue : u ∈ e) :
    ∃ C ∈ comps K, e ∈ C :=
  ⟨compOf K u,mem_comps.mpr ⟨u,mem_verts_of_mem he ue,rfl⟩,
    mem_compOf.mpr ⟨he,u,ue,.rfl⟩⟩

variable (d : CleanColumn N A g)
include d

theorem crossing (safe : ∀ C ∈ comps K, ¬ Disjoint (verts C) V →
      Disjoint (verts C) (insert w U)) (sub : e ⊆ insert w U)
    (hi : i ∈ I) (ik : D i ∈ K) (jp : P j ⊆ U) (ij : {i,j} ∈ linkedPairs)
    (cnt : (missing N A g e K).card = 2) :
    ∀ t ∈ missing N A g e K, t ∈ B ∧ Crosses (P i) (P j) t := by
  obtain ⟨C,hc,ic⟩ := component ik (mem_insert_self _ _)
  have dis := safe _ hc (not_disjoint_iff.mpr
    ⟨_,mem_verts_of_mem ic (mem_insert_self _ _),port g hi⟩)
  obtain ⟨W,wb,dW⟩ := (d.witness i j ij).2
  have lost : ∀ f ∈ W, Crosses (P i) (P j) f → f ∈ missing N A g e K := by
    rintro f hf ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    obtain ⟨uf,up⟩ := mem_inter.mp hu
    obtain ⟨vf,vp⟩ := mem_inter.mp hv
    have uc := mem_verts_of_mem ic (mem_insert_of_mem up)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => disjoint_left.mp dis uc
      (sub (eq ▸ uf)),d.exterior_sub (wb hf)⟩,?_⟩
    intro fk
    have fc := (isClosedIn_of_mem_comps hc).2 _ fk (not_disjoint_iff.mpr ⟨u,uf,uc⟩)
    exact disjoint_left.mp dis (mem_verts_of_mem fc vf) (mem_insert_of_mem (jp vp))
  obtain ⟨l,hl,m,hm,ne,pl,pm⟩ := dW.bridges
  have eq : ({l,m} : System α) = missing N A g e K := eq_of_subset_of_card_le
    (insert_subset (lost l hl pl) (singleton_subset_iff.mpr (lost m hm pm))) (by rw [cnt,card_pair ne])
  rw [←eq]
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact ⟨wb hl,pl⟩
  exact ⟨wb hm,pm⟩

theorem two_cuts (h : FiveHost H N A) (safe : ∀ C ∈ comps K, ¬ Disjoint (verts C) V →
      Disjoint (verts C) (insert w U)) (sub : e ⊆ insert w U) (eb : e ∈ B)
    (cnt : (missing N A g e K).card = 2) : False := by
  let M := missing N A g e K
  have lost : ∀ i ∈ I, D i ∉ K → D i ∈ M := fun i hi nk =>
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => d.spoke_out hi (eq.symm ▸ eb),d.spoke_mem hi⟩,nk⟩
  have surv : ∃ i ∈ I, D i ∈ K := by
    by_contra! no
    have sub : (I).image D ⊆ M := image_subset_iff.mpr fun i hi => lost i hi (no i hi)
    have le := card_le_card sub
    rw [card_image_of_injOn (fun _ hi _ hj => not_imp_not.mp
      (fun ne => d.spoke_inj hi hj ne)),show (I).card = 4 by decide] at le
    exact (by decide : ¬ (4 ≤ (2 : ℕ))) (le.trans cnt.le)
  obtain ⟨i,hi,ik⟩ := surv
  obtain ⟨j,hj,ij⟩ := (show ∀ i ∈ I, ∃ j ∈ ({4,5} : Finset ℕ), {i,j} ∈ linkedPairs
    by decide) i hi
  have jp : P j ⊆ U := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have old : M ⊆ B := fun _ hm => (d.crossing safe sub hi ik jp ij cnt _ hm).1
  have all : ∀ k ∈ I, D k ∈ K := fun k hk => by_contra fun nk =>
    d.spoke_out hk (old (lost k hk nk))
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < M.card by change 0 < (missing N A g e K).card;omega)
  have a := (d.crossing safe sub (i:=0) (j:=5) (by decide) (all _ (by decide))
    subset_union_right (by decide) cnt t ht).2
  have b := (d.crossing safe sub (i:=3) (j:=4) (by decide) (all _ (by decide))
    subset_union_left (by decide) cnt t ht).2
  have count {X Y : Finset α} (dis : Disjoint X Y) (meet : Crosses X Y t) :
      2 ≤ (t ∩ (X ∪ Y)).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right)]
    exact Nat.add_le_add meet.1.card_pos meet.2.card_pos
  have d05 := (d.apart 5 (by decide) 0 (by decide) (by decide)).symm
  have d34 := (d.apart 4 (by decide) 3 (by decide) (by decide)).symm
  have both : Disjoint (P 0 ∪ P 5) (P 3 ∪ P 4) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨(d.diagram h).d03,(d.apart _ (by decide) _ (by decide) (by decide)).symm⟩,
      d.apart _ (by decide) _ (by decide) (by decide),d.apart _ (by decide) _ (by decide) (by decide)⟩
  have le := card_le_card (show t ∩ (P 0 ∪ P 5) ∪ t ∩ (P 3 ∪ P 4) ⊆ t from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint (both.mono inter_subset_right inter_subset_right),
    d.lin.card3 _ (mem_filter.mp (old ht)).1] at le
  have := count d05 a
  have := count d34 b
  omega

theorem no_cut (h : FiveHost H N A) (p4 : P 4 = {x,r}) (p5 : P 5 = {y,s})
    (old : ({x,y,w} : Finset α) ∈ B)
    (_sub : K ⊆ insert {x,y} ((G).erase {x,y,w})) (pair : {x,y} ∈ K)
    (est : ShortBound K T V x y r s w) : False := by
  let M := missing N A g {x,y,w} K
  have xp : x ∈ P 4 := by rw [p4];simp
  have yp : y ∈ P 5 := by rw [p5];simp
  have sp : s ∈ P 5 := by rw [p5];simp
  obtain ⟨sm,positive,zero,two⟩ := est
  change M.card ≤ 2 at sm
  by_cases eq : M.card = 2
  · obtain ⟨fr,fs,fw⟩ := two eq
    have safe : ∀ C ∈ comps K, ¬ Disjoint (verts C) V → Disjoint (verts C) (insert w U) := by
      intro C hc meet
      have avoid : {x,y} ∉ C := fun pc => meet (positive (show 0 < M.card by omega) _ hc pc)
      apply disjoint_left.mpr
      intro u uc hu
      have not_pair : u ∉ ({x,y} : Finset α) := fun up =>
        avoid ((isClosedIn_of_mem_comps hc).2 _ pair (not_disjoint_iff.mpr ⟨u,up,uc⟩))
      simp only [ends,p4,p5,mem_insert,mem_union,mem_singleton] at hu
      rcases hu with rfl|(rfl|rfl)|(rfl|rfl)
      · exact meet (fw _ hc uc).1
      · exact not_pair (by simp)
      · exact meet (fr _ hc uc).1
      · exact not_pair (by simp)
      exact meet (fs _ hc uc).1
    apply d.two_cuts h safe _ old eq
    simp [ends,p4,p5,insert_subset_iff]
  obtain ⟨C,hc,pc⟩ := component pair (mem_insert_self _ _)
  obtain ⟨sep,near⟩ := d.few_cuts h xp yp sp old (by simp) (by simp) hc pc
    (show M.card ≤ 1 by omega)
  by_cases em : M.card = 0
  · exact (zero em).elim (fun ct => sep (ct _ hc pc)) (near em)
  exact sep (positive (show 0 < M.card by omega) _ hc pc)

end JSP621.Score.CleanColumn
