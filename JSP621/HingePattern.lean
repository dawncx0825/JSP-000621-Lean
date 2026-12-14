module
public import JSP621.Hinge
public import JSP621.CopyClass
public import JSP621.CopyFacts
public import JSP621.Twin

/-! The three neighbours of a row of low-degree points in a forbidden
copy or in a block cannot have exactly one disjoint pair. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset Score Block Obstruction
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α} {G D : System α}
  {A : System ℕ} {p : ℕ → α}

def Pattern (D : System α) : Prop :=
  ∀ e ∈ D, (∀ i ∈ e, deg D i ≤ 2) →
    (∀ i ∈ e, 2 ≤ deg D i) ∧
    ∀ f ∈ D, f ≠ e → ¬ Disjoint e f →
    ∀ l ∈ D, ¬ Disjoint e l → ¬ Disjoint f l →
    ∀ j ∈ D, ¬ Disjoint e j → ¬ Disjoint f j → ¬ Disjoint l j

instance (D : System α) : Decidable (Pattern D) := by
  unfold Pattern
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

private theorem pat_copy : ∀ D ∈ ({five,six} : Finset (System ℕ)), Pattern D := by
  decide +kernel

private theorem pat_block : ∀ k : Fin 3, Pattern (base k) := by
  decide +kernel

private theorem lift_pattern (d : Label A D p) (pat : Pattern A) : Pattern D := by
  have lift : ∀ e ∈ D, ∃ a ∈ A, a.image p = e := by
    intro e he
    rw [← d.eq] at he
    exact mem_image.mp he
  have back : ∀ e ∈ A, ∀ f ∈ A, ¬ Disjoint (e.image p) (f.image p) → ¬ Disjoint e f := by
    intro e he f hf hn
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx'
    exact not_disjoint_iff.mpr ⟨i,hi,d.inj (mem_verts_of_mem hf hj) (mem_verts_of_mem he hi) eq ▸ hj⟩
  intro e he₀ le
  obtain ⟨e,he,rfl⟩ := lift _ he₀
  obtain ⟨low,h⟩ := pat _ he (fun i hi => by
    rw [d.degree (mem_verts_of_mem he hi)]
    exact le _ (mem_image_of_mem _ hi))
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← d.degree (mem_verts_of_mem he hi)]
    exact low _ hi
  intro f hf₀ ne ef l hl₀ el fl j hj₀ ej fj
  obtain ⟨f,hf,rfl⟩ := lift _ hf₀
  obtain ⟨l,hl,rfl⟩ := lift _ hl₀
  obtain ⟨j,hj,rfl⟩ := lift _ hj₀
  obtain ⟨i,il,ij⟩ := not_disjoint_iff.mp (h _ hf (fun eq => ne (eq ▸ rfl))
    (back _ he _ hf ef) _ hl (back _ he _ hl el) (back _ hf _ hl fl)
    _ hj (back _ he _ hj ej) (back _ hf _ hj fj))
  exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem p il,mem_image_of_mem p ij⟩

theorem copy_pattern (h : Copy D) : Pattern D := by
  obtain ⟨A,hA,p,hp⟩ := h
  exact lift_pattern hp (pat_copy A hA)

theorem block_pattern {a : Occ α} (h : Valid D D a) : Pattern a.1 := by
  obtain ⟨_,_,k,p,hp,he,_⟩ := h
  refine lift_pattern (p := p) ⟨?_,he.symm⟩ (pat_block k)
  exact hp.mono (fun _ hi => by
    obtain ⟨e,he,hi⟩ := in_verts_iff.mp hi
    exact label_mem he hi)

def spoke (g : Fin 7 → α) (i : Fin 7) : Finset α :=
  if i = 0 then {g 3,g 4,g 0} else if i = 1 then {g 4,g 5,g 1} else {g 3,g 6,g 2}

theorem row_support (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (sub : D ⊆ swap g G) (i : Fin 7) (hi : i ∈ ({0,1,2} : Finset (Fin 7))) :
    D.filter (g i ∈ ·) ⊆ {row g,spoke g i} := by
  intro e he
  obtain ⟨he,ie⟩ := mem_filter.mp he
  have r := (mem_union.mp (sub he)).resolve_right fun h =>
    disjoint_left.mp hd (mem_image_of_mem g hi) (mem_verts_of_mem h ie)
  rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at r
  rcases r with rfl|rfl|rfl|rfl
  · exact mem_insert_self _ _
  all_goals
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [hg.eq_iff,spoke] at ie ⊢

theorem row_absent (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (sub : D ⊆ swap g G) (pat : Pattern D) : row g ∉ D := by
  intro re
  obtain ⟨low,bad⟩ := pat _ re (fun x hx => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ((card_le_card (row_support hg hd sub i hi)).trans (card_insert_le _ _)).trans
      (by simp))
  have arms : ∀ i ∈ ({0,1,2} : Finset (Fin 7)), spoke g i ∈ D := by
    intro i hi
    have eq := eq_of_subset_of_card_le (row_support hg hd sub i hi)
      ((card_insert_le _ _).trans (by simpa [deg] using low _ (mem_image_of_mem g hi)))
    exact (mem_filter.mp (show spoke g i ∈ D.filter (g i ∈ ·) by rw [eq];simp)).1
  have ne : spoke g 0 ≠ row g := by
    intro eq
    have hm : g 3 ∈ row g := eq ▸ (show g 3 ∈ spoke g 0 by simp [spoke])
    simp [row,hg.eq_iff] at hm
  have m : ∀ i ∈ ({0,1,2} : Finset (Fin 7)), ¬ Disjoint (row g) (spoke g i) := by
    intro i hi
    refine not_disjoint_iff.mpr ⟨_,mem_image_of_mem g hi,?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [spoke]
  apply bad _ (arms 0 (by decide)) ne (m 0 (by decide))
    _ (arms 1 (by decide)) (m 1 (by decide)) (not_disjoint_iff.mpr ⟨g 4,by simp [spoke],by simp [spoke]⟩)
    _ (arms 2 (by decide)) (m 2 (by decide)) (not_disjoint_iff.mpr ⟨g 3,by simp [spoke],by simp [spoke]⟩)
  simp [spoke,disjoint_left,hg.eq_iff]

theorem row_low (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (sub : D ⊆ swap g G) (pat : Pattern D) : ∀ x ∈ row g, deg D x ≤ 1 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have unique : ∀ e ∈ D.filter (g i ∈ ·), e = spoke g i := by
    intro e he
    exact mem_singleton.mp ((mem_insert.mp (row_support hg hd sub i hi he)).resolve_left
      (fun eq => row_absent hg hd sub pat (eq ▸ (mem_filter.mp he).1)))
  exact card_le_one.mpr fun _ he _ hf => (unique _ he).trans (unique _ hf).symm

end JSP621.Hinge
