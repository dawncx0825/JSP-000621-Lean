module
public import JSP621.ColumnSide

/-! The global charge for the three upper-row reductions. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
local notation "S" => (outliers K V X)

noncomputable def distinguished (K : System α) (Y X : Finset α) :=
  comps K \ outliers K Y X

local notation "M" => distinguished K V X

def separate (K : System α) (Y X : Finset α) :=
  ∀ C ∈ comps K, X ∈ C → Disjoint (verts C) Y

variable (m : ColumnEdit H N A g K X E i j)
include m

theorem incidence_sum :
    ∑ C ∈ comps K, ∑ x ∈ verts C, (fee x : ℤ) ≤
      3 * ((F).card : ℤ) + (Q).card + (E \ X).card := by
  have pair : (comps K : Set (System α)).PairwiseDisjoint verts :=
    fun _ hc _ hd ne => disjoint_verts_of_comps hc hd ne
  rw [← sum_biUnion pair]
  have sub : (comps K).biUnion verts ⊆ verts K := biUnion_subset.mpr
    (fun _ hc => verts_mono (isClosedIn_of_mem_comps hc).1)
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (f:=fun x => (fee x : ℤ))
    (by intros;omega))
  have bd : ∑ x ∈ verts K, deg F x ≤ 3 * (F).card := by
    rw [← incidence_degree,positions,card_sigma]
    have le : ∑ e ∈ F, (e ∩ verts K).card ≤ ∑ _e ∈ F, 3 :=
      sum_le_sum fun _ he => (card_le_card inter_subset_left).trans
        ((m.col.linear m.host).card3 _ (mem_insert_of_mem
          (mem_of_mem_erase (mem_sdiff.mp he).1))).le
    simpa [mul_comm] using le
  have bound (Y : Finset α) : ∑ x ∈ verts K, (if x ∈ Y then (1 : ℤ) else 0) ≤ Y.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show (verts K).filter (· ∈ Y) ⊆ Y from
      fun _ h => (mem_filter.mp h).2)
  simp only [charge,Nat.cast_add,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,sum_add_distrib]
  exact add_le_add (add_le_add (by exact_mod_cast bd) (bound _)) (bound _)

theorem edge_count (Y : Finset α) :
    ((comps K).filter (Y ∈ ·)).card = if Y ∈ K then 1 else 0 := by
  split
  · rename_i yk
    obtain ⟨C,hc,yc⟩ := mem_biUnion.mp
      (show Y ∈ (comps K).biUnion id by rw [biUnion_comps (fun _ => m.no_empty)];exact yk)
    apply card_eq_one.mpr
    refine ⟨C,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hc,yc⟩,?_⟩⟩
    intro Z h
    obtain ⟨hz,yz⟩ := mem_filter.mp h
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (disjoint_of_comps (fun _ => m.no_empty) hz hc ne) yz yc
  rename_i yn
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h =>
    yn ((isClosedIn_of_mem_comps (mem_filter.mp h).1).1 (mem_filter.mp h).2))

theorem pair_sum : ∑ C ∈ comps K, columnPair C X = if X.card = 2 then 1 else 0 := by
  by_cases k : X.card = 2
  · have xk := m.kept.mpr (ne_empty_iff_nonempty.mpr (card_pos.mp (by omega)))
    simp only [columnPair,k,and_true,ite_true,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [m.edge_count,ite_eq_left xk]
    simp
  simp [columnPair,k]

theorem price_sum : ∑ C ∈ M, columnPrice C (g 0) X ≤
    2 * ((M).card : ℤ) + 2 + (if X.card = 3 then 2 else 0) := by
  have z : ((M).filter (g 0 ∈ verts ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro R hr Z hz
    obtain ⟨hr,vr⟩ := mem_filter.mp hr
    obtain ⟨hz,vz⟩ := mem_filter.mp hz
    exact Classical.byContradiction fun ne => disjoint_left.mp
      (disjoint_verts_of_comps (mem_sdiff.mp hr).1 (mem_sdiff.mp hz).1 ne) vr vz
  have xc : ((M).filter (fun C => X ∈ C ∧ X.card = 3)).card ≤ if X.card = 3 then 1 else 0 := by
    split
    · rename_i sz
      have le := card_le_card (filter_subset_filter (X ∈ ·)
        (show M ⊆ comps K from sdiff_subset))
      rw [m.edge_count] at le
      simp only [sz,and_true]
      exact le.trans (by split <;> decide)
    rename_i sz
    simp [sz]
  simp only [columnPrice,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  split_ifs at * <;> omega

theorem special_count (b : ℕ) (allow : X ∈ K → separate K V X → 1 ≤ b) :
    (M).card ≤ 1 + 2 * (if V ∈ K then 0 else 1) + b := by
  let R := (comps K).filter (fun C => ¬ Disjoint (verts C) V)
  have ss : R ⊆ comps K := filter_subset _ _
  have rem : ((M) \ R).card ≤ b := by
    rcases ((M) \ R).eq_empty_or_nonempty with eq|ne
    · rw [eq,card_empty];omega
    have loc : ∀ Z ∈ (M) \ R, Z ∈ comps K ∧ X ∈ Z ∧ Disjoint (verts Z) V := by
      intro Z hz
      simp only [distinguished,outliers,R,mem_sdiff,mem_filter] at hz
      tauto
    obtain ⟨C,hc⟩ := ne
    obtain ⟨ck,xc,dc⟩ := loc C hc
    have unique : ∀ Z ∈ comps K, X ∈ Z → Z = C := fun Z hz xz =>
      Classical.byContradiction fun n =>
        disjoint_left.mp (disjoint_of_comps (fun _ => m.no_empty) hz ck n) xz xc
    exact le_trans (card_le_one.mpr (fun Z hz Y hy =>
      (unique Z (loc _ hz).1 (loc _ hz).2.1).trans (unique Y (loc _ hy).1 (loc _ hy).2.1).symm))
      (allow ((isClosedIn_of_mem_comps ck).1 xc) fun Z hz xz => (unique Z hz xz).symm ▸ dc)
  have bound : R.card ≤ 1 + 2 * (if V ∈ K then 0 else 1) := by
    split
    · rename_i vk
      have sub : R ⊆ (comps K).filter (V ∈ ·) := fun _ h => mem_filter.mpr
        ⟨ss h,(isClosedIn_of_mem_comps (ss h)).2 _ vk (Disjoint.symm.mt (mem_filter.mp h).2)⟩
      exact (card_le_card sub).trans (by rw [m.edge_count,ite_eq_left vk])
    have dis : (R : Set (System α)).PairwiseDisjoint (fun C => verts C ∩ V) :=
      fun _ hc _ hd n => (disjoint_verts_of_comps (ss hc) (ss hd) n).mono
        inter_subset_left inter_subset_left
    have le := card_le_card (show R.biUnion (fun C => verts C ∩ V) ⊆ V from
      biUnion_subset.mpr fun _ _ => inter_subset_right)
    rw [card_biUnion dis,(m.col.diagram m.host).top_card] at le
    have lo := sum_le_sum (s:=R) (f:=fun _ => 1) (g:=fun C => (verts C ∩ V).card)
      (fun _ h => (not_disjoint_iff.mp (mem_filter.mp h).2).imp
        (fun _ hit => mem_inter.mpr hit) |> card_pos.mpr)
    simpa using lo.trans le
  have := card_sdiff_add_card_inter M R
  have := card_le_card (show M ∩ R ⊆ R from inter_subset_right)
  omega

end JSP621.Score.ColumnEdit
