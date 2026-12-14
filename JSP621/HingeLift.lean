module
public import JSP621.HingeCost
/-! Connectivity, cost and incidence identities of the crossed pair. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α} {G : System α}

theorem connected (nt : T g ∉ G) (co : Connected (old g G)) : Connected (swap g G) := by
  let M := swap g G
  let L := old g G
  have rm : R g ⊆ M := subset_union_left
  have hf : row g ∈ R g := by rw [layout];exact mem_insert_self _ _
  refine ⟨⟨_,rm hf⟩,?_⟩
  have aux : ∀ A B : System α, row g ∈ A → B.Nonempty → Disjoint A B → A ∪ B = M →
      1 ≤ (verts A ∩ verts B).card := by
    intro A B fa nb d eq
    by_contra! sm
    have sep : Disjoint (verts A) (verts B) :=
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have ra : R g ⊆ A := by
      intro e er
      rcases mem_union.mp (eq.symm ▸ rm er : e ∈ A ∪ B) with h|h
      · exact h
      obtain ⟨y,hy⟩ := touches er
      exact (disjoint_left.mp sep (mem_verts_of_mem fa (mem_inter.mp hy).2)
        (mem_verts_of_mem h (mem_inter.mp hy).1)).elim
    have tp : T g ∪ E g ⊆ verts A := by
      have := verts_mono ra
      rw [support] at this
      exact subset_union_right.trans this
    have bl : B ⊆ G := by
      intro e eb
      have m : e ∈ M := eq ▸ mem_union_right A eb
      exact (mem_union.mp m).resolve_left (fun er => disjoint_left.mp d (ra er) eb)
    have va : verts (L \ B) ⊆ verts A := by
      intro y hy
      obtain ⟨e,eh,ye⟩ := in_verts_iff.mp hy
      obtain ⟨el,en⟩ := mem_sdiff.mp eh
      rw [show L = insert (T g) (insert (E g) G) by rfl,mem_insert,mem_insert] at el
      rcases el with rfl|rfl|el
      · exact tp (mem_union_left _ ye)
      · exact tp (mem_union_right _ ye)
      have em : e ∈ M := mem_union_right _ el
      exact mem_verts_of_mem ((mem_union.mp (eq.symm ▸ em : e ∈ A ∪ B)).resolve_right en) ye
    have le := co.2 (L \ B) B
      ⟨T g,mem_sdiff.mpr ⟨mem_insert_self _ _,fun b => nt (bl b)⟩⟩ nb sdiff_disjoint
      (sdiff_union_of_subset (bl.trans ((subset_insert _ _).trans (subset_insert _ _))))
    rw [disjoint_iff_inter_eq_empty.mp (sep.mono_left va),card_empty] at le
    omega
  intro A B na nb d eq
  rcases mem_union.mp (eq.symm ▸ rm hf : row g ∈ A ∪ B) with ha|hb
  · exact aux _ _ ha nb d eq
  rw [inter_comm]
  exact aux _ _ hb na d.symm ((union_comm _ _).trans eq)

theorem apart (hd : Disjoint (row g) (verts G)) : Disjoint (R g) G := by
  apply disjoint_left.mpr
  intro e he eg
  obtain ⟨z,hz⟩ := touches he
  exact disjoint_left.mp hd (mem_inter.mp hz).2 (mem_verts_of_mem eg (mem_inter.mp hz).1)

theorem counts (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (ne' : E g ∉ G) :
    size (swap g G) = size (old g G) + 5 ∧
    value unitCost (swap g G) = value unitCost (old g G) - 1 := by
  have vs : verts (swap g G) = row g ∪ verts (old g G) := by
    rw [swap,verts_union,support,union_assoc,union_assoc,old,verts_insert,verts_insert]
  have n := congrArg Finset.card vs
  have ds : Disjoint (row g) (verts (old g G)) := by
    rw [old,verts_insert,verts_insert,← union_assoc]
    exact disjoint_union_right.mpr ⟨disjoint hg,hd⟩
  rw [card_union_of_disjoint ds,cardRow hg] at n
  have m : (swap g G).card = (old g G).card + 2 := by
    rw [swap,card_union_of_disjoint (apart hd),cardR hg,old,card_insert_of_notMem
      (show T g ∉ insert (E g) G by simp [ne hg,nt]),card_insert_of_notMem ne']
    omega
  have := exact_cost hg hd hn
  unfold size
  rw [ordinary_value,ordinary_value]
  constructor <;> omega

theorem grid_degree (hg : Function.Injective g) (p : α) :
    deg ({T g,E g} : System α) p ≤ deg (R g) p := by
  have check : ∀ i : Fin 7, deg ({{3,4,5},{3,4,6}} : System (Fin 7)) i ≤ deg grid i := by
    decide +kernel
  by_cases hr : p ∈ Set.range g
  · obtain ⟨i,rfl⟩ := hr
    have eq : ∀ A : System (Fin 7), deg (A.image (Finset.image g)) (g i) = deg A i := by
      intro A
      have same : (A.image (Finset.image g)).filter (g i ∈ ·) =
          (A.filter (i ∈ ·)).image (Finset.image g) := by
        ext e
        simp only [mem_filter,mem_image]
        constructor
        · rintro ⟨⟨f,hf,rfl⟩,hm⟩; obtain ⟨j,hj,he⟩ := mem_image.mp hm
          exact ⟨f,⟨hf,hg he ▸ hj⟩,rfl⟩
        rintro ⟨f,⟨hf,hi⟩,rfl⟩
        exact ⟨⟨f,hf,rfl⟩,mem_image_of_mem g hi⟩
      rw [deg,same,card_image_of_injective _ (image_injective hg)];rfl
    have orig : ({T g,E g} : System α) =
        ({{3,4,5},{3,4,6}} : System (Fin 7)).image (Finset.image g) := by
      simp only [T,E,image_insert,image_singleton]
    rw [orig,R,eq,eq]
    exact check _
  have ez : (({T g,E g} : System α).filter (p ∈ ·)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    simp only [mem_filter,mem_insert,mem_singleton] at he
    rcases he with ⟨rfl|rfl,h⟩ <;> obtain ⟨i,_,hi⟩ := mem_image.mp h <;> exact hr ⟨i,hi⟩
  rw [deg,ez,card_empty]
  exact Nat.zero_le _
end JSP621.Hinge
