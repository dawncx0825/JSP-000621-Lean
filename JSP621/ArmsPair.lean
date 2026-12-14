module
public import JSP621.Arms
public import JSP621.Insertion

/-! Paired reductions for Liu §5, using only an edge-minimal violation of
the weak bound. The exclusion also applies when the two groups of base
edges do not by themselves exhaust the host. -/
@[expose] public section

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k b : Fin 3}
  {g u : ℕ → α} {f l : Finset α} {i j : ℕ}

/-- Outside the two sets of base edges, one prescribed interior point
suffices to meet every remaining edge touching this block. -/
def ExposedOff (H : System α) (k : Fin 3) (g : ℕ → α) (B : System α) : Prop :=
  ∃ x ∈ inside g, ∀ e ∈ externalEdges H k g, e ∉ B → x ∈ e

theorem TwoArms.exposedOff (a : TwoArms H k g f l i j) {B : System α}
    (hm : ∃ e ∈ externalEdges H k g, e ∈ B) : ExposedOff H k g B := by
  obtain ⟨e,he,he'⟩ := hm
  rw [a.arms,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · refine ⟨g j,mem_image_of_mem _ a.pos',?_⟩
    intro r hr hn
    rw [a.arms,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact (hn he').elim
    exact a.flip.first
  · refine ⟨g i,mem_image_of_mem _ a.pos,?_⟩
    intro r hr hn
    rw [a.arms,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact a.first
    exact (hn he').elim

private theorem inside_subset (hb : edges k g ⊆ H) : inside g ⊆ verts H := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hm : i ∈ (base k).biUnion id := by
    rw [(incidence k).2.1]
    exact mem_union_right _ hi
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp hm
  exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)

/-- Two disjoint interiors with the stated cover property can be put
back at cost at most six. No condition on the relative end placement. -/
theorem cover_paired (ha : InA H) (hx : ExposedOff H k g (edges b u))
    (hy : ExposedOff H b u (edges k g)) :
    tau H ≤ tau (del H (inside g ∪ inside u)) + 6 := by
  obtain ⟨x,hx,hxf⟩ := hx
  obtain ⟨y,hy,hyf⟩ := hy
  obtain ⟨T,_,ht,hxt,hbt⟩ := prescribe k g hx
  obtain ⟨S,_,hs,hys,hbs⟩ := prescribe b u hy
  obtain ⟨U,hu,_⟩ := exists_tauSet (ha.mono (del_subset H (inside g ∪ inside u))).edges_nonempty
  have hs' : S ⊆ T ∪ S ∪ U := Subset.trans subset_union_right subset_union_left
  have ht' : T ⊆ T ∪ S ∪ U := Subset.trans subset_union_left subset_union_left
  have htr : IsTransversal H (T ∪ S ∪ U) := by
    intro e he
    by_cases he₁ : e ∈ edges k g
    · exact isTransversal_mono ht' hbt _ he₁
    by_cases he₂ : e ∈ edges b u
    · exact isTransversal_mono hs' hbs _ he₂
    by_cases hd : Disjoint e (inside g)
    · by_cases hu' : Disjoint e (inside u)
      · exact isTransversal_mono subset_union_right hu.1 _
          (mem_filter.mpr ⟨he,disjoint_union_right.mpr ⟨hd,hu'⟩⟩)
      exact ⟨y,mem_inter.mpr ⟨hyf _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,he₂⟩,hu'⟩) he₁,
        hs' hys⟩⟩
    exact ⟨x,mem_inter.mpr ⟨hxf _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,he₁⟩,hd⟩) he₂,
      ht' hxt⟩⟩
  have := (tau_le_card htr).trans (card_union_le _ _)
  have := card_union_le T S
  have := hu.2
  omega

theorem weak_no_paired (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hu : Set.InjOn u ↑interior) (hb' : edges b u ⊆ H)
    (hd : Disjoint (inside g) (inside u))
    (hx : ExposedOff H k g (edges b u)) (hy : ExposedOff H b u (edges k g)) : False := by
  have hs := union_subset (inside_subset hb) (inside_subset hb')
  have h14 : (inside g ∪ inside u).card = 14 := by
    rw [card_union_of_disjoint hd]
    unfold inside
    rw [card_image_of_injOn hg,card_image_of_injOn hu]
    decide
  have hle := mini _ (del_ssubset hs (card_pos.mp (by omega)))
  have hv := card_verts_eq_del hs
  have ht := cover_paired ha hx hy
  omega

/-- If each of two disjoint blocks has exactly two contacts, they
cannot *each* have even one external edge belonging to the other's base. -/
theorem weak_no_mutual (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hu : Set.InjOn u ↑interior) (hb' : edges b u ⊆ H)
    (hd : Disjoint (inside g) (inside u))
    (hcg : (contacts H k g).card = 2) (hcu : (contacts H b u).card = 2)
    (hx : ∃ e ∈ externalEdges H k g, e ∈ edges b u)
    (hy : ∃ e ∈ externalEdges H b u, e ∈ edges k g) : False := by
  obtain ⟨_,_,_,_,ag⟩ := weak_arms ha bad mini hg hb hcg
  obtain ⟨_,_,_,_,au⟩ := weak_arms ha bad mini hu hb' hcu
  exact weak_no_paired ha bad mini hg hb hu hb' hd (ag.exposedOff hx) (au.exposedOff hy)

end JSP621.Block

namespace JSP621.Block
open E757 PA757 Finset
variable {α β : Type*} [DecidableEq α] {H : System α}
  {P : Finset β} {k : β → Fin 3} {g : β → ℕ → α}

/-- In an edge-minimal failure, any simultaneous restoration of
disjoint interiors must pay strictly more than 28/9 per block on average. -/
theorem weak_family_budget (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hn : P.Nonempty) (hg : ∀ a ∈ P, Set.InjOn (g a) ↑interior)
    (hb : ∀ a ∈ P, edges (k a) (g a) ⊆ H)
    (hd : (P : Set β).PairwiseDisjoint (fun a => inside (g a)))
    (c : β → ℕ)
    (cover : ∀ a ∈ P, ∃ T : Finset α, T.card ≤ c a ∧
      IsTransversal (edges (k a) (g a)) T ∧
      ∀ e ∈ externalEdges H (k a) (g a), e ∉ P.biUnion (fun b => edges (k b) (g b)) →
        (e ∩ T).Nonempty) :
    28 * P.card < 9 * ∑ a ∈ P, c a := by
  let I := P.biUnion (fun a => inside (g a))
  let B := P.biUnion (fun a => edges (k a) (g a))
  have hv : I ⊆ verts H :=
    biUnion_subset_iff_forall_subset.mpr (fun a h => inside_subset (hb a h))
  have hc : I.card = 7 * P.card := by
    have h7 : ∀ a ∈ P, (inside (g a)).card = 7 := by
      intro a h
      unfold inside
      rw [card_image_of_injOn (hg a h)]
      decide
    unfold I
    rw [card_biUnion hd, sum_congr rfl h7,sum_const,smul_eq_mul,mul_comm]
  have hpos := card_pos.mpr hn
  have hR := mini _ (del_ssubset hv (card_pos.mp (by omega)))
  have hdv := card_verts_eq_del hv
  obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (del_subset H I)).edges_nonempty
  choose! T ht using cover
  have hs : (P.biUnion T).card ≤ ∑ a ∈ P, c a :=
    (card_biUnion_le).trans (sum_le_sum fun a h => (ht a h).1)
  have hsub : ∀ a ∈ P, T a ⊆ U ∪ P.biUnion T :=
    fun a h x hx => mem_union_right _ (mem_biUnion.mpr ⟨a,h,hx⟩)
  have htr : IsTransversal H (U ∪ P.biUnion T) := by
    intro e he
    by_cases hB : e ∈ B
    · obtain ⟨a,h,hmem⟩ := mem_biUnion.mp hB
      exact isTransversal_mono (hsub a h) (ht a h).2.1 e hmem
    by_cases hI : Disjoint e I
    · exact isTransversal_mono subset_union_left hU.1 e (mem_filter.mpr ⟨he,hI⟩)
    obtain ⟨x,hxe,hxI⟩ := not_disjoint_iff.mp hI
    obtain ⟨a,h,hx⟩ := mem_biUnion.mp hxI
    have he' : e ∈ externalEdges H (k a) (g a) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun he' => hB (mem_biUnion.mpr ⟨a,h,he'⟩)⟩,
        not_disjoint_iff.mpr ⟨x,hxe,hx⟩⟩
    obtain ⟨y,hy⟩ := (ht a h).2.2 e he' hB
    exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,hsub a h (mem_inter.mp hy).2⟩⟩
  have := (tau_le_card htr).trans (card_union_le _ _)
  have := hU.2
  omega

/-- A simultaneous seven-for-three reduction. There is no assumption that
the base-edge sets are disjoint, only the interiors. Each block is allowed
an arbitrary number of links already covered by any selected base. -/
theorem weak_no_exposed_family (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hn : P.Nonempty) (hg : ∀ a ∈ P, Set.InjOn (g a) ↑interior)
    (hb : ∀ a ∈ P, edges (k a) (g a) ⊆ H)
    (hd : (P : Set β).PairwiseDisjoint (fun a => inside (g a)))
    (hex : ∀ a ∈ P, ExposedOff H (k a) (g a) (P.biUnion (fun b => edges (k b) (g b)))) :
    False := by
  have hc : 28 * P.card < 9 * ∑ _a ∈ P, 3 := by
    apply weak_family_budget ha bad mini hn hg hb hd (fun _ => 3)
    intro a h
    obtain ⟨x,hx,hxe⟩ := hex a h
    obtain ⟨T,_,ht,hxt,htr⟩ := prescribe (k a) (g a) hx
    exact ⟨T,ht,htr,fun e he hn => ⟨x,mem_inter.mpr ⟨hxe e he hn,hxt⟩⟩⟩
  rw [sum_const,smul_eq_mul] at hc
  omega

/-- More than one ninth of the selected blocks have neither arm supplied
by a selected base. This applies to every nonempty subfamily. -/
theorem weak_source_density (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hn : P.Nonempty) (hg : ∀ a ∈ P, Set.InjOn (g a) ↑interior)
    (hb : ∀ a ∈ P, edges (k a) (g a) ⊆ H)
    (hd : (P : Set β).PairwiseDisjoint (fun a => inside (g a)))
    (hc : ∀ a ∈ P, (contacts H (k a) (g a)).card = 2) :
    P.card < 9 * (P.filter (fun a => Disjoint (externalEdges H (k a) (g a))
      (P.biUnion (fun b => edges (k b) (g b))))).card := by
  let B := P.biUnion (fun b => edges (k b) (g b))
  let src := fun a => Disjoint (externalEdges H (k a) (g a)) B
  let c := fun a => 3 + if src a then 1 else 0
  have hcost : 28 * P.card < 9 * ∑ a ∈ P, c a := by
    apply weak_family_budget ha bad mini hn hg hb hd c
    intro a h
    obtain ⟨f,l,i,j,ar⟩ := weak_arms ha bad mini (hg _ h) (hb _ h) (hc _ h)
    by_cases hs : src a
    · have hi : g a i ∈ inside (g a) := mem_image_of_mem _ ar.pos
      have hj : g a j ∈ inside (g a) := mem_image_of_mem _ ar.pos'
      obtain ⟨z,_,T,_,ht,hx,hy,htr⟩ := prescribe_two (k a) (g a) hi hj
      have h4 : c a = 4 := by simp [c,hs]
      refine ⟨insert z T,(card_insert_le _ _).trans (by omega),htr,?_⟩
      intro e he _
      rw [ar.arms,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact ⟨_,mem_inter.mpr ⟨ar.first,mem_insert_of_mem hx⟩⟩
      exact ⟨_,mem_inter.mpr ⟨ar.flip.first,mem_insert_of_mem hy⟩⟩
    · obtain ⟨x,hx,hxe⟩ := ar.exposedOff (B := B) (not_disjoint_iff.mp hs)
      obtain ⟨T,_,ht,hxt,htr⟩ := prescribe (k a) (g a) hx
      have h3 : c a = 3 := by simp [c,hs]
      exact ⟨T,by omega,htr,fun e he hn => ⟨x,mem_inter.mpr ⟨hxe e he hn,hxt⟩⟩⟩
  unfold c at hcost
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,mul_one] at hcost
  change P.card < 9 * (P.filter fun a => src a).card
  omega

/-- Among disjoint blocks with two contacts each, some block has neither
arm in any selected base. Applying this to every nonempty subfamily
precludes a cycle of contacts supplied by neighboring bases. -/
theorem weak_arms_source (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hn : P.Nonempty) (hg : ∀ a ∈ P, Set.InjOn (g a) ↑interior)
    (hb : ∀ a ∈ P, edges (k a) (g a) ⊆ H)
    (hd : (P : Set β).PairwiseDisjoint (fun a => inside (g a)))
    (hc : ∀ a ∈ P, (contacts H (k a) (g a)).card = 2) :
    ∃ a ∈ P, Disjoint (externalEdges H (k a) (g a))
      (P.biUnion (fun b => edges (k b) (g b))) := by
  by_contra! h
  apply weak_no_exposed_family ha bad mini hn hg hb hd
  intro a hmem
  obtain ⟨_,_,_,_,ar⟩ := weak_arms ha bad mini (hg _ hmem) (hb _ hmem) (hc _ hmem)
  exact ar.exposedOff (not_disjoint_iff.mp (h a hmem))

end JSP621.Block
