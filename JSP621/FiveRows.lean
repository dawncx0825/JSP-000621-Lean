module
public import JSP621.FivePairSum

/-! Counting components incident with either retained row. When a
row is discarded we count its surviving points individually. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {K R : System α} {g : ℕ → α}
  {E : Finset α}

def absent (K : System α) (e : Finset α) : ℕ := if e ∈ K then 0 else 1

noncomputable def hits (K : System α) (E : Finset α) :=
  (comps K).filter fun C => (verts C ∩ E).Nonempty

theorem row_single (ek : E ∈ K) (xe : E.Nonempty) : (hits K E).card ≤ 1 := by
  obtain ⟨x,hx⟩ := xe
  have sub : hits K E ⊆ (comps K).filter (fun C => x ∈ verts C) := by
    intro C hc
    obtain ⟨hc,z,hz⟩ := mem_filter.mp hc
    have ec := (isClosedIn_of_mem_comps hc).2 _ ek (not_disjoint_iff.mpr
      ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩)
    exact mem_filter.mpr ⟨hc,mem_verts_of_mem ec hx⟩
  exact (card_le_card sub).trans (at_most_one (U := verts)
    (fun _ hc _ hb ne => disjoint_verts_of_comps hc hb ne) x)

theorem row_points : (hits K E).card ≤ (E ∩ verts K).card := by
  have sub : hits K E ⊆ (E ∩ verts K).biUnion (fun x => (comps K).filter fun C => x ∈ verts C) := by
    intro C hc
    obtain ⟨hc,z,hz⟩ := mem_filter.mp hc
    obtain ⟨zc,ze⟩ := mem_inter.mp hz
    exact mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨ze,verts_mono (isClosedIn_of_mem_comps hc).1 zc⟩,
      mem_filter.mpr ⟨hc,zc⟩⟩
  have cnt := sum_le_sum (s := E ∩ verts K) (fun x _ => at_most_one
    (P := comps K) (U := verts) (fun _ hc _ hb ne => disjoint_verts_of_comps hc hb ne) x)
  rw [sum_const,smul_eq_mul,mul_one] at cnt
  exact (card_le_card sub).trans (card_biUnion_le.trans cnt)

theorem special_count (miss : bot g ∉ K → g 6 ∉ verts K) :
    (special g K).card ≤ 2 + 2 * absent K (top g) + absent K (bot g) := by
  have sub : special g K ⊆ hits K (top g) ∪ hits K (bot g) := by
    intro C hc
    obtain ⟨hc,x,hx⟩ := mem_filter.mp hc
    obtain ⟨xc,xe⟩ := mem_inter.mp hx
    exact mem_union.mpr ((mem_union.mp xe).imp
      (fun h => mem_filter.mpr ⟨hc,x,mem_inter.mpr ⟨xc,h⟩⟩)
      (fun h => mem_filter.mpr ⟨hc,x,mem_inter.mpr ⟨xc,h⟩⟩))
  have t : (hits K (top g)).card ≤ 1 + 2 * absent K (top g) := by
    unfold absent
    split
    · rename_i tk
      simpa using row_single tk (insert_nonempty _ _)
    have cnt : (top g).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    exact row_points.trans ((card_le_card inter_subset_left).trans cnt)
  have b : (hits K (bot g)).card ≤ 1 + absent K (bot g) := by
    unfold absent
    split
    · rename_i bk
      simpa using row_single bk (insert_nonempty _ _)
    rename_i nb
    have sb : bot g ∩ verts K ⊆ {g 4,g 5} := by
      intro x hx
      exact (mem_insert.mp (mem_inter.mp hx).1).resolve_left fun eq =>
        miss nb (eq ▸ (mem_inter.mp hx).2)
    exact row_points.trans ((card_le_card sb).trans card_le_two)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem special_separate (cnt : (special g K).card = 2) :
    ∀ C ∈ comps K, top g ∈ C → bot g ∉ C := by
  intro C hc tc bc
  have sub : special g K ⊆ {C} := by
    intro B hb
    obtain ⟨hb,x,hx⟩ := mem_filter.mp hb
    obtain ⟨xb,xe⟩ := mem_inter.mp hx
    have xc := (mem_union.mp xe).elim (mem_verts_of_mem tc) (mem_verts_of_mem bc)
    apply mem_singleton.mpr
    by_contra ne
    exact disjoint_left.mp (disjoint_verts_of_comps hb hc ne) xb xc
  have := (card_le_card sub).trans (card_singleton _).le
  omega

theorem absent_insert (er : E ∉ R) :
    (insert E R \ K).card = (R \ K).card + absent K E := by
  unfold absent
  split
  · rename_i ek
    have eq : insert E R \ K = R \ K := by
      ext e
      simp only [mem_sdiff,mem_insert]
      grind
    rw [eq,add_zero]
  rename_i nk
  have eq : insert E R \ K = insert E (R \ K) := by
    ext e
    simp only [mem_sdiff,mem_insert]
    grind
  rw [eq,card_insert_of_notMem (fun h => er (mem_sdiff.mp h).1)]

local notation "M" => insert (top g) (insert (bot g) R)

theorem row_gain (tr : top g ∉ insert (bot g) R) (br : bot g ∉ R)
    (miss : bot g ∉ K → g 6 ∉ verts K) (hk : K ⊆ M) (tk : tau K = tau M) :
    value unitCost M + 2 * ((R \ K).card : ℤ) + 2 * absent K (top g) + 4 * absent K (bot g) ≤
      value unitCost K := by
  have cnt := card_sdiff_add_card_eq_card hk
  rw [absent_insert tr,absent_insert br] at cnt
  have pts : absent K (bot g) ≤ (verts M \ verts K).card := by
    unfold absent
    split
    · exact Nat.zero_le _
    rename_i nb
    exact card_pos.mpr ⟨g 6,mem_sdiff.mpr ⟨mem_verts_of_mem
      (show bot g ∈ M from mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _),miss nb⟩⟩
  have := card_sdiff_add_card_eq_card (verts_mono hk)
  rw [ordinary_value,ordinary_value]
  omega

theorem row_tight (tr : top g ∉ insert (bot g) R) (br : bot g ∉ R)
    (miss : bot g ∉ K → g 6 ∉ verts K) (hk : K ⊆ M) (tk : tau K = tau M)
    (lo : 2 ≤ value unitCost M)
    (hi : 6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 2 + 9 * ((R \ K).card : ℤ) +
      (if 2 ≤ (R \ K).card then (2 : ℤ) else 0)) :
    R ⊆ K ∧ bot g ∈ K ∧ value unitCost M = 2 ∧
      (top g ∈ K → K = M ∧ (special g K).card = 2) := by
  have gain := row_gain tr br miss hk tk
  have cap := special_count miss
  have zero : (R \ K).card = 0 := by split at hi <;> omega
  have rk := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
  have bk : bot g ∈ K := by
    by_contra bad
    have : absent K (bot g) = 1 := ite_eq_right bad
    split at hi <;> omega
  refine ⟨rk,bk,by split at hi <;> omega,fun topk => ⟨?_,?_⟩⟩
  · exact Subset.antisymm hk (insert_subset topk (insert_subset bk rk))
  have : absent K (top g) = 0 := ite_eq_left topk
  have : absent K (bot g) = 0 := ite_eq_left bk
  split at hi <;> omega
end JSP621.Score.Five
