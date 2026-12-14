module
public import JSP621.TriangleClass
public import JSP621.TriangleCost

/-! A triangular subdivision is connected and leaves all surviving
base scores unchanged. Each old label has the same degree. -/
@[expose] public section
namespace JSP621.Triangle
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {L : System α}
  {b : Occ α}

theorem pieces_apart (hg : Function.Injective g) (hd : Disjoint (row g) (verts L)) :
    Disjoint (R g) L := by
  apply disjoint_left.mpr
  intro e he hl
  have n := new_size hg he
  rw [disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left
    (show e ⊆ verts L from fun _ h => mem_verts_of_mem hl h)),card_empty] at n
  omega

theorem connected (co : Connected L) (he : tip g ∈ L) : Connected (swap L g) := by
  let M := swap L g
  have rm : R g ⊆ M := subset_union_left
  let f : Finset α := {g 0,g 1,g 3}
  have hf : f ∈ R g := by rw [layout];exact mem_insert_self _ _
  refine ⟨⟨f,rm hf⟩,?_⟩
  have aux : ∀ A B : System α, f ∈ A → B.Nonempty → Disjoint A B → A ∪ B = M →
      1 ≤ (verts A ∩ verts B).card := by
    intro A B fa nb d eq
    by_contra! sm
    have sep : Disjoint (verts A) (verts B) :=
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have ra : R g ⊆ A := by
      intro e er
      rcases mem_union.mp (eq.symm ▸ rm er : e ∈ A ∪ B) with h|h
      · exact h
      have touch : (f ∩ e).Nonempty := by
        rw [layout,mem_insert,mem_insert,mem_singleton] at er
        rcases er with rfl|rfl|rfl
        · exact ⟨g 0,by simp [f]⟩
        · exact ⟨g 1,by simp [f]⟩
        exact ⟨g 0,by simp [f]⟩
      obtain ⟨y,hy⟩ := touch
      exact (disjoint_left.mp sep (mem_verts_of_mem fa (mem_inter.mp hy).1)
        (mem_verts_of_mem h (mem_inter.mp hy).2)).elim
    have tp : tip g ⊆ verts A := by
      have := verts_mono ra
      rw [support] at this
      exact subset_union_right.trans this
    have bl : B ⊆ L.erase (tip g) := by
      intro e eb
      have m : e ∈ M := eq ▸ mem_union_right A eb
      exact (mem_union.mp m).resolve_left (fun er => disjoint_left.mp d (ra er) eb)
    have va : verts (L \ B) ⊆ verts A := by
      intro y hy
      obtain ⟨e,eh,ye⟩ := in_verts_iff.mp hy
      obtain ⟨el,en⟩ := mem_sdiff.mp eh
      by_cases et : e = tip g
      · exact tp (et ▸ ye)
      have em : e ∈ M := mem_union_right _ (mem_erase.mpr ⟨et,el⟩)
      exact mem_verts_of_mem ((mem_union.mp (eq.symm ▸ em : e ∈ A ∪ B)).resolve_right en) ye
    have le := co.2 (L \ B) B ⟨tip g,mem_sdiff.mpr ⟨he,fun b => (mem_erase.mp (bl b)).1 rfl⟩⟩
      nb sdiff_disjoint (sdiff_union_of_subset (bl.trans (erase_subset _ _)))
    rw [disjoint_iff_inter_eq_empty.mp (sep.mono_left va),card_empty] at le
    omega
  intro A B na nb d eq
  rcases mem_union.mp (eq.symm ▸ rm hf : f ∈ A ∪ B) with ha|hb
  · exact aux _ _ ha nb d eq
  rw [inter_comm]
  exact aux _ _ hb na d.symm ((union_comm _ _).trans eq)

theorem counts (hg : Function.Injective g) (hd : Disjoint (row g) (verts L))
    (he : tip g ∈ L) (ht : tau (swap L g) = tau L + 1) :
    size (swap L g) = size L + 5 ∧ value unitCost (swap L g) = value unitCost L - 1 := by
  have verts_eq : verts (swap L g) = row g ∪ verts L := by
    rw [swap,verts_union,support,union_assoc,← verts_insert,insert_erase he]
  have n := congrArg Finset.card verts_eq
  rw [card_union_of_disjoint hd,cardRow hg] at n
  have m : (swap L g).card = L.card + 2 := by
    rw [swap,card_union_of_disjoint ((pieces_apart hg hd).mono_right (erase_subset _ _)),
      cardR hg,card_erase_of_mem he]
    have := card_pos.mpr (show L.Nonempty from ⟨_,he⟩)
    omega
  unfold size
  rw [ordinary_value,ordinary_value]
  constructor <;> omega

theorem same_score (hg : Function.Injective g) (hd : Disjoint (row g) (verts L))
    (he : tip g ∈ L) (hc : ClassQ (L.erase (tip g)))
    (hb : Valid (swap L g) (swap L g) b) :
    Valid L L b ∧ score (swap L g) b.1 b.2 = score L b.1 b.2 := by
  have sb := no_touch hg (hd.mono_right (verts_mono (erase_subset _ _))) hc hb
  have sl := sb.trans (erase_subset _ _)
  have vb : Valid L L b := ⟨sl,sl,hb.2.2⟩
  refine ⟨vb,?_⟩
  have ds := pieces_apart hg hd
  have aux : swap L g \ L.erase (tip g) = R g := by
    ext e
    simp only [swap,mem_union,mem_sdiff,mem_erase]
    have : e ∈ R g → e ∉ L := fun h => disjoint_left.mp ds h
    tauto
  have cut : L \ L.erase (tip g) = {tip g} := by
    ext e;simp only [mem_sdiff,mem_erase,mem_singleton];grind
  have counts : (positions (R g) b.2).card = (positions {tip g} b.2).card := by
    rw [incidence_degree,incidence_degree]
    apply sum_congr rfl
    intro i hi
    have nf : i ∉ row g := fun h => disjoint_left.mp hd h (vb.support hi)
    have hv : i ≠ g 0 ∧ i ≠ g 1 ∧ i ≠ g 2 := by simpa [row] using nf
    have n1 : g 3 ≠ g 4 := hg.ne (by decide)
    have n2 : g 3 ≠ g 5 := hg.ne (by decide)
    have n3 : g 4 ≠ g 5 := hg.ne (by decide)
    have eq : (R g).filter (i ∈ ·) = if i ∈ tip g then
        (if i = g 3 then {{g 0,g 1,g 3}} else if i = g 4 then {{g 1,g 2,g 4}} else
          {{g 2,g 0,g 5}}) else ∅ := by
      ext e
      simp only [layout,mem_filter,mem_insert,mem_singleton,tip,image_insert,image_singleton]
      split_ifs <;> simp only [mem_singleton,notMem_empty] <;> grind
    unfold deg
    rw [eq,filter_singleton]
    split_ifs <;> simp
  have h1 := positions_add (show L.erase (tip g) ⊆ swap L g from subset_union_right) sb b.2
  have h2 := positions_add (erase_subset (tip g) L) sb b.2
  rw [aux,counts] at h1
  rw [cut] at h2
  unfold score
  rw [h1,h2]

end JSP621.Triangle
