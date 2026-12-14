module
public import JSP621.SharedBoth

/-! A block meeting only one new arm can be relabeled on the original
triple. The unused arm consumes its only external incidence. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Packing Score Block
variable {α : Type*} [DecidableEq α] {G M : System α} {a : Occ α}
  {p q z y u : α}

def Witness (S : System α) (U : Finset α) (v : α) : Prop :=
  ∃ b, Valid S S b ∧ score S b.1 b.2 = 2 ∧ U ∈ b.1 ∧ v ∈ b.2 ∧ ¬U ⊆ b.2

local notation "A" => (insert p (insert z (singleton y)) : Finset α)
local notation "B" => (insert q (insert z (singleton u)) : Finset α)
local notation "U" => (insert z (insert y (singleton u)) : Finset α)

theorem single (gm : G ⊆ M) (vm : B ∈ M) (pf : p ∉ verts G) (qf : q ∉ verts G)
    (up : u ≠ p) (uz : u ≠ z) (uy : u ≠ y) (va : Valid M M a)
    (pos : 0 < score M a.1 a.2) (sub : a.1 ⊆ insert A G)
    (da : A ∈ a.1) (nb : B ∉ a.1) (n₀ : p ∉ a.2) (zi : z ∈ a.2)
    (lin : ∀ e ∈ G, (e ∩ U).card ≤ 1) : Witness (insert U G) U z := by
  have uniq : ∀ e ∈ M, e ∉ a.1 → ∀ x ∈ e, x ∈ a.2 → e = B ∧ x = z := by
    intro e he ne x xe xi
    have small : (positions (M \ a.1) a.2).card ≤ 1 := by unfold score at pos;omega
    have eq : (⟨e,x⟩ : Σ _ : Finset α, α) = ⟨B,z⟩ := card_le_one.mp small _
      (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,ne⟩,mem_inter.mpr ⟨xe,xi⟩⟩) _
      (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨vm,nb⟩,mem_inter.mpr ⟨by simp,zi⟩⟩)
    exact ⟨congrArg Sigma.fst eq,congrArg Sigma.snd eq⟩
  have ui : u ∉ a.2 := fun h => uz (uniq _ vm nb u (by simp) h).2
  have uv : u ∉ verts a.1 := by
    intro hu
    obtain ⟨e,he,ue⟩ := in_verts_iff.mp hu
    have ne : e ≠ A := fun eq => (show u ∉ A by simp [up,uz,uy]) (eq ▸ ue)
    have eg := (mem_insert.mp (sub he)).resolve_left ne
    obtain ⟨x,hx⟩ := (va.squash he da (fun s => ui (s ue))
      (fun s => n₀ (s (by simp))) ne).1
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    have xp : x ≠ p := fun eq => pf (eq ▸ mem_verts_of_mem eg xe)
    have xy := (mem_insert.mp xa).resolve_left xp
    have eq := card_le_one.mp (lin _ eg) u (mem_inter.mpr ⟨ue,by simp⟩) x
      (mem_inter.mpr ⟨xe,by simp at xy; simp;tauto⟩)
    simp [←eq,uz,uy] at xy
  let f : α → α := fun t => if t = p then u else t
  have inj : Set.InjOn f ↑(verts a.1) := by
    intro x hx y hy h
    have nx : x ≠ u := fun ex => uv (ex ▸ hx)
    have ny : y ≠ u := fun ey => uv (ey ▸ hy)
    unfold f at h
    split_ifs at h <;> grind
  have fi : a.2.image f = a.2 := by
    calc
      _ = a.2.image id := image_congr fun x hx => ite_eq_right (show x ≠ p from fun h => n₀ (h ▸ hx))
      _ = _ := image_id
  have rest : a.1.erase A ⊆ G := fun _ h =>
    (mem_insert.mp (sub (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1
  have fixed : (a.1.erase A).image (image f) = a.1.erase A := by
    conv => rhs;rw [←image_id (s := a.1.erase A)]
    apply image_congr
    intro e he
    change e.image f = e
    conv => rhs;rw [←image_id (s := e)]
    exact image_congr fun x hx => ite_eq_right (show x ≠ p from
      fun h => pf (h ▸ mem_verts_of_mem (rest he) hx))
  have map : a.1.image (image f) = insert U (a.1.erase A) := by
    have zp : z ≠ p := fun h => n₀ (h ▸ zi)
    have yp : y ≠ p := by
      intro h
      have big := va.two_inside da
      rw [h] at big
      have small := card_le_card (show (insert p (insert z {p}) : Finset α) ∩ a.2 ⊆ {z} by
        intro t ht
        simp at ht ⊢
        grind)
      rw [card_singleton] at small
      omega
    have eq : (A).image f = U := by ext; simp [f,zp,yp];tauto
    conv => lhs;rw [←insert_erase da,image_insert,eq,fixed]
  let R := insert U (a.1.erase A)
  have inc : R ⊆ insert U G := insert_subset_insert _ rest
  refine ⟨(R,a.2),⟨inc,inc,?_⟩,?_,mem_insert_self _ _,zi,fun s => ui (s (by simp))⟩
  · obtain ⟨k,r,hr,er,ir⟩ := va.2.2
    have into : ∀ i ∈ ends ∪ interior, r i ∈ verts a.1 := by
      intro i hi
      rw [er]
      rw [←(incidence k).2.1] at hi
      obtain ⟨e,he,ie⟩ := mem_biUnion.mp hi
      exact mem_verts_of_mem (mem_image_of_mem _ he) (mem_image_of_mem _ ie)
    refine ⟨k,f ∘ r,fun i hi j hj h => hr hi hj (inj (into _ hi) (into _ hj) h),?_,?_⟩
    · change R = _
      unfold R
      rw [←map,er,edges,image_image,edges]
      apply image_congr
      intro e _
      simp only [Function.comp_apply,image_image]
    · change a.2 = _
      rw [←fi,ir,inside,image_image];rfl
  · have no : positions (insert U G \ R) a.2 = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨e,x⟩ h
      obtain ⟨em,xm⟩ := mem_sigma.mp h
      obtain ⟨eg,en⟩ := mem_sdiff.mp em
      have he := (mem_insert.mp eg).resolve_left fun eq => en (mem_insert.mpr (.inl eq))
      have na : e ∉ a.1 := fun h => en (mem_insert_of_mem (mem_erase.mpr
        ⟨fun eq => pf (mem_verts_of_mem he (by rw [eq];simp)),h⟩))
      have eq := (uniq _ (gm he) na _ (mem_inter.mp xm).1 (mem_inter.mp xm).2).1
      exact qf (mem_verts_of_mem he (by rw [eq];simp))
    change score _ R a.2 = 2
    simp [score,no]

end JSP621.Crown
