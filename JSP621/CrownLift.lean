module
public import JSP621.Crown
/-! Connectivity, cost and incidence identities of the centered expansion. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G : System α}

theorem connected (nt : T g ∉ G) (co : Connected (old g G)) : Connected (swap g G) := by
  let M := swap g G
  let L := old g G
  have rm : R g ⊆ M := subset_union_left
  have hf : row g ∈ R g := by
    rw [layout]
    have eq : row g = {g 2,g 0,g 1} := by
      simp only [row,image_insert,image_singleton]
      ext p; simp only [mem_insert,mem_singleton];tauto
    rw [eq];simp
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
    have tp : T g ⊆ verts A := by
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
      rw [show L = insert (T g) G by rfl,mem_insert] at el
      rcases el with rfl|el
      · exact tp ye
      have em : e ∈ M := mem_union_right _ el
      exact mem_verts_of_mem ((mem_union.mp (eq.symm ▸ em : e ∈ A ∪ B)).resolve_right en) ye
    have le := co.2 (L \ B) B
      ⟨T g,mem_sdiff.mpr ⟨mem_insert_self _ _,fun b => nt (bl b)⟩⟩ nb sdiff_disjoint
      (sdiff_union_of_subset (bl.trans (subset_insert _ _)))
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

theorem old_tau (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    tau (old g G) = tau G + 1 := by
  have lo := cr _ (show T g ∈ old g G from mem_insert_self _ _)
  rw [old,erase_insert nt] at lo
  obtain ⟨S,hs,_⟩ := exists_tauSet hn
  have tr : IsTransversal (old g G) (insert (g 3) S) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨g 3,by simp [T]⟩
    exact isTransversal_mono (subset_insert _ _) hs.1 _ he
  have := (tau_le_card tr).trans (card_insert_le _ _)
  rw [hs.2] at this
  unfold old at *
  omega

theorem exact_cost (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    tau (swap g G) = tau (old g G) + 1 := by
  rw [swap_eq,(data hg hd hn nt cr).tau_swap hn,old_tau hn nt cr]

theorem neLeaf (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    ¬ Compatible (swap g G) := by
  rw [swap_eq]
  exact (data hg hd hn nt cr).incompatible (Subset.refl _) (mem_insert_self _ _)

theorem counts (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    size (swap g G) = size (old g G) + 5 ∧
    value unitCost (swap g G) = value unitCost (old g G) - 1 := by
  have vs : verts (swap g G) = row g ∪ verts (old g G) := by
    rw [swap,verts_union,support,union_assoc,old,verts_insert]
  have n := congrArg Finset.card vs
  have ds : Disjoint (row g) (verts (old g G)) := by
    rw [old,verts_insert]
    exact disjoint_union_right.mpr ⟨disjoint hg,hd⟩
  rw [card_union_of_disjoint ds,cardRow hg] at n
  have m : (swap g G).card = (old g G).card + 2 := by
    rw [swap,card_union_of_disjoint (apart hd),cardR hg,old,card_insert_of_notMem nt]
    omega
  have := exact_cost hg hd hn nt cr
  unfold size
  rw [ordinary_value,ordinary_value]
  constructor <;> omega

theorem grid_degree (hg : Function.Injective g) (p : α) :
    deg ({T g} : System α) p ≤ deg (R g) p := by
  have check : ∀ i : Fin 6, deg ({{3,4,5}} : System (Fin 6)) i ≤ deg grid i := by
    decide +kernel
  by_cases hr : p ∈ Set.range g
  · obtain ⟨i,rfl⟩ := hr
    have eq : ∀ A : System (Fin 6), deg (A.image (Finset.image g)) (g i) = deg A i := by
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
    have orig : ({T g} : System α) =
        ({{3,4,5}} : System (Fin 6)).image (Finset.image g) := by
      simp only [T,image_insert,image_singleton]
    rw [orig,R,eq,eq]
    exact check _
  have ez : (({T g} : System α).filter (p ∈ ·)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    simp only [mem_filter,mem_singleton] at he
    rcases he with ⟨rfl,h⟩; obtain ⟨i,_,hi⟩ := mem_image.mp h; exact hr ⟨i,hi⟩
  rw [deg,ez,card_empty]
  exact Nat.zero_le _
theorem critical (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (cr : Critical (old g G)) :
    Critical (swap g G) := by
  let x := g 0
  let y := g 1
  let t := g 2
  let c := g 3
  let u := g 4
  let v := g 5
  let M := Leaf.swap G {x,c,u} {y,c,v} x y t
  have dt := data hg hd hn nt cr
  have teq := old_tau hn nt cr
  have eT : T g = {c,u,v} := by simp only [T,c,u,v,image_insert,image_singleton]
  rw [old,eT] at teq cr
  rw [eT] at nt
  rw [swap_eq]
  let T : Finset α := {c,u,v}
  have no : ∀ e ∈ insert T G, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨c,by simp [T]⟩
    exact hn _ he
  change Critical M
  have tm : tau M = tau G + 2 := dt.tau_swap hn
  intro e he
  have arm : e = {x,c,u} ∨ e = {y,c,v} → tau (M.erase e) < tau M := by
    intro ha
    apply lt_of_le_of_ne (tau_mono (dt.edges_nonempty hn) (erase_subset _ _))
    intro eq
    have ar := dt.arms_essential hn (erase_subset e M) eq
    rcases ha with rfl|rfl
    · exact notMem_erase _ _ ar.1
    · exact notMem_erase _ _ ar.2
  simp only [M, Leaf.swap, mem_insert] at he
  rcases he with rfl|h|h|he
  · obtain ⟨R,hr,_⟩ := exists_tauSet hn
    have hit : IsTransversal (M.erase {t,x,y}) (insert c R) := by
      intro r h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      simp only [M,Leaf.swap,mem_insert] at h
      rcases h with h|rfl|rfl|h
      · contradiction
      · exact ⟨c,by simp⟩
      · exact ⟨c,by simp⟩
      exact isTransversal_mono (subset_insert _ _) hr.1 _ h
    exact lt_of_le_of_lt ((tau_le_card hit).trans (card_insert_le _ _)) (by rw [tm,hr.2];omega)
  · exact arm (.inl h)
  · exact arm (.inr h)
  obtain ⟨R,hr,_⟩ := exists_tauSet (E := (insert T G).erase e)
    (fun _ h => no _ (mem_of_mem_erase h))
  have ht : T ≠ e := fun eq => nt (show T ∈ G from eq.symm ▸ he)
  obtain ⟨p,hp⟩ := hr.1 T (mem_erase.mpr ⟨ht,mem_insert_self _ _⟩)
  obtain ⟨pt,pr⟩ := mem_inter.mp hp
  have low : R.card < tau G + 1 := by
    rw [hr.2,← teq]
    exact cr _ (mem_insert_of_mem he)
  have step : ∀ w, (w = x ∨ w = y) → (w = x ∨ p = c ∨ p = u) →
      (w = y ∨ p = c ∨ p = v) → tau (M.erase e) < tau M := by
    intro w tab fst snd
    have hit : IsTransversal (M.erase e) (insert w R) := by
      intro r h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      simp only [M,Leaf.swap,mem_insert] at h
      rcases h with rfl|rfl|rfl|h
      · exact ⟨w,by simp;tauto⟩
      · rcases fst with h|h
        · exact ⟨w,by simp [h]⟩
        exact ⟨p,mem_inter.mpr ⟨by simp;tauto,mem_insert_of_mem pr⟩⟩
      · rcases snd with h|h
        · exact ⟨w,by simp [h]⟩
        exact ⟨p,mem_inter.mpr ⟨by simp;tauto,mem_insert_of_mem pr⟩⟩
      exact isTransversal_mono (subset_insert _ _) hr.1 _ (mem_erase.mpr ⟨ne,mem_insert_of_mem h⟩)
    exact lt_of_le_of_lt ((tau_le_card hit).trans (card_insert_le _ _)) (by omega)
  simp only [T,mem_insert,mem_singleton] at pt
  by_cases pv : p = v
  · exact step x (by tauto) (by tauto) (by tauto)
  exact step y (by tauto) (by tauto) (by tauto)

end JSP621.Crown
