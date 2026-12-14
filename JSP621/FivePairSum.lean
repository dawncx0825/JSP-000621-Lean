module
public import JSP621.FivePairFee
public import JSP621.ExteriorLower

/-! The common-point replacement has at most one exceptional block.
At excess two it requires two lost old triples. At smaller excess the
extra unit of slack pays for its entire score. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α} {w u v : α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)

theorem at_most_one {β : Type*} {P : Finset β} {U : β → Finset α}
    (dis : (P : Set β).PairwiseDisjoint U) (x : α) :
    (P.filter fun b => x ∈ U b).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  by_contra ne
  exact disjoint_left.mp (dis hb hc ne) xb xc

variable (a : FiveFrame N A g)
include a

theorem pair_special (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (hk : K ⊆ M) (ck : Critical K)
    (kc : C ∈ comps K) (arm : (verts C ∩ (top g ∪ bot g)).Nonempty) :
    6 * value unitCost C ≤ 2 * (fee R K v (verts C) : ℤ) + 6 +
      (if g 0 ∈ verts C then (if 2 ≤ (R \ K).card then (2 : ℤ) else 0) else 0) := by
  have cs := (isClosedIn_of_mem_comps kc).1.trans hk
  have kn := (cl.1.mono hk).edges_nonempty
  have sm : size M < size H := by have := pair_size a hw hu hf hl; omega
  have core := first.smaller M cl sm C cs (ck.component kn kc) (component_connected kn kc)
  obtain ⟨P,hp⟩ := exists_maximizing M C
  have bound := (core P hp).1.resolve_right fun h => pair_leaf a hw cl cs arm h.2.2
  let c : ℕ := if excess (value unitCost C) (amount C P) = 2 then
      (if 2 ≤ (R \ K).card then 2 else 0) else 3
  have pay : ∀ b ∈ P, 3 * score C b.1 b.2 ≤
      2 * fee R K v b.2 + (if g 0 ∈ b.2 then c else 0) := by
    intro b hb
    apply pair_payment a hw hf hl rob kc cs (hp.1.1 b hb) (hp.2.1 b hb)
    · intro one
      have ne : excess (value unitCost C) (amount C P) ≠ 2 :=
        fun eq => by have := (core P hp).2 eq b hb; omega
      simp [c,ne]
    intro many
    unfold c
    rw [ite_eq_left many]
    split <;> decide
  have agg := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    fee_sum _ _ _ hp.1.2] at agg
  let F := P.filter fun b => g 0 ∈ b.2
  change 3 * amount C P ≤ 2 * fee R K v (P.biUnion Prod.snd) + F.card * c at agg
  have card : F.card ≤ 1 := at_most_one hp.1.2 _
  have cap : F.card * c ≤ c := (Nat.mul_le_mul_right c card).trans (one_mul c).le
  have sub : P.biUnion Prod.snd ⊆ verts C := by
    intro z hz
    obtain ⟨b,hb,zb⟩ := mem_biUnion.mp hz
    exact (hp.1.1 b hb).support zb
  have mono : fee R K v (P.biUnion Prod.snd) ≤ fee R K v (verts C) := fee_mono v sub
  have combined : 3 * amount C P ≤ 2 * fee R K v (verts C) + c :=
    agg.trans (Nat.add_le_add (Nat.mul_le_mul_left _ mono) cap)
  unfold excess at bound
  split
  · unfold c excess at combined
    split at combined
    · split at combined <;> omega
    omega
  rename_i no
  have eq : F = ∅ := eq_empty_of_forall_notMem fun b hb =>
    no ((hp.1.1 b (mem_filter.mp hb).1).support (mem_filter.mp hb).2)
  rw [eq,card_empty,zero_mul] at agg
  omega

theorem pair_side_proper (cd : C ⊆ D) : C ⊂ J := by
  have ba : bot g ∈ A := by
    simpa only [bot,image_insert,image_singleton] using a.label.edge (show {6,4,5} ∈ five by decide)
  have bj : bot g ∈ J := mem_del_of_not_mem (a.sub ba) (by
    have x : g 0 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
    have y : g 0 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
    have z : g 0 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
    simp [bot,x,y,z])
  exact ⟨cd.trans pair_to_del,fun h => (mem_sdiff.mp (mem_filter.mp (cd (h bj))).1).2 ba⟩

theorem pair_side_bound (hl : {g 3,w,v} ∈ N \ A) (hk : K ⊆ M)
    (P : Finset (System α)) (cp : P ⊆ comps K)
    (no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty)
    (c : System α → ℕ) (slots : ∀ C ∈ P, Slots J C (c C)) :
    (∑ C ∈ P, c C) ≤ (R \ K).card := by
  rcases P.eq_empty_or_nonempty with pe|ne
  · rw [pe,sum_empty]
    exact Nat.zero_le _
  obtain ⟨cl,cr,co⟩ := a.del_ok 0 (by decide)
  have side : ∀ C ∈ P, C ⊆ D ∧ Disjoint (verts C) (verts A) := fun _ hc =>
    pair_side a ((isClosedIn_of_mem_comps (cp hc)).1.trans hk) (no _ hc)
  have strict := strict_matching co cl.1.edges_nonempty cr _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (cp hc),pair_side_proper a (side _ hc).1⟩)
    (fun _ hc _ hb => disjoint_verts_of_comps (cp hc) (cp hb))
    (fun _ hc => (slots _ hc).capacity)
  have sub : P.biUnion (links J) ⊆ insert {g 3,w,v} (R \ K) := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨en,nk⟩ := mem_sdiff.mp (surviving_links J K (mem_biUnion.mpr ⟨C,cp hc,ec⟩))
    obtain ⟨en,avoid⟩ := mem_filter.mp en
    obtain ⟨z,hz⟩ := (mem_filter.mp ec).2
    obtain ⟨ze,zc⟩ := mem_inter.mp hz
    have na : e ∈ N \ A := mem_sdiff.mpr ⟨en,fun ea =>
      disjoint_left.mp (side _ hc).2 zc (mem_verts_of_mem ea ze)⟩
    by_cases three : g 3 ∈ e
    · exact mem_insert.mpr (Or.inl ((a.arm (i:=3) (by decide)).unique ⟨na,three⟩ ⟨hl,by simp⟩))
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_of_mem
      (mem_filter.mpr ⟨na,disjoint_right.mpr ?_⟩),nk⟩)
    intro x hx xe
    rcases mem_insert.mp hx with rfl|eq
    · exact disjoint_left.mp avoid xe (mem_singleton_self _)
    exact three (mem_singleton.mp eq ▸ xe)
  exact Nat.le_of_lt_succ (strict.trans_le ((card_le_card sub).trans (card_insert_le _ _)))

theorem pair_aggregate (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (hk : K ⊆ M) (ck : Critical K) :
    6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 2 + 9 * ((R \ K).card : ℤ) +
      (if 2 ≤ (R \ K).card then (2 : ℤ) else 0) := by
  have kn := (cl.1.mono hk).edges_nonempty
  obtain ⟨cj,cr,co⟩ := a.del_ok 0 (by decide)
  have sj := (size_sub (show J ⊆ N from del_subset _ _)).trans sz
  let P := comps K \ special g K
  have sp : special g K ⊆ comps K := filter_subset _ _
  have cp : P ⊆ comps K := sdiff_subset
  have no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty :=
    fun _ h p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨cp h,p⟩)
  let bonus : ℤ := if 2 ≤ (R \ K).card then 2 else 0
  have piece : ∀ C ∈ comps K, ∃ k : ℕ, (C ∈ P → Slots J C k) ∧
      (C ∈ special g K → k = 2) ∧
      6 * value unitCost C ≤ 2 * (fee R K v (verts C) : ℤ) + 3 * k +
        (if g 0 ∈ verts C then bonus else 0) := by
    intro C hc
    by_cases sc : C ∈ special g K
    · refine ⟨2,fun h => ((mem_sdiff.mp h).2 sc).elim,fun _ => rfl,?_⟩
      have := pair_special a first sz hw hu hf hl cl rob hk ck hc (mem_filter.mp sc).2
      unfold bonus
      omega
    have cs := (isClosedIn_of_mem_comps hc).1.trans hk
    obtain ⟨cd,dis⟩ := pair_side a cs (no C (mem_sdiff.mpr ⟨hc,sc⟩))
    obtain ⟨k,_,slots,le⟩ := exterior_charge first cj.1.1 cr co rob sj
      (cl.sub cs) (pair_side_proper a cd) (ck.component kn hc) (component_connected kn hc)
    refine ⟨k,fun _ => slots,fun h => (sc h).elim,?_⟩
    have pos := fee_transfer hl a hw hc dis (Subset.refl _) (Subset.refl _) cd
    have z : (positions (C \ C) (verts C)).card = 0 := by simp [positions]
    have out : g 0 ∉ verts C := fun h => disjoint_left.mp dis h (a.label.vertex (by decide))
    rw [ite_eq_right out]
    unfold incidences at le
    omega
  choose! c data using piece
  have side := pair_side_bound a hl hk P cp no c (fun _ hc => (data _ (cp hc)).1 hc)
  have total : (∑ C ∈ P, c C) + (special g K).card * 2 = ∑ C ∈ comps K, c C := by
    have eq : (∑ C ∈ special g K, c C) = (special g K).card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ special g K, c C = 2 from fun C hc =>
        (data _ (sp hc)).2.1 hc),sum_const,smul_eq_mul]
    rw [← eq]
    exact sum_sdiff sp
  have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
    ← sum_filter,sum_const,nsmul_eq_mul] at agg
  have uni := at_most_one (P := comps K) (U := verts) (fun _ hc _ hb ne =>
    disjoint_verts_of_comps hc hb ne) (g 0)
  have cap := total_fee (K := K) (v := v) cl
  have ceil : (∑ C ∈ comps K, c C) ≤ (R \ K).card + (special g K).card * 2 :=
    total.ge.trans (Nat.add_le_add_right side _)
  unfold bonus at agg
  split at agg <;> omega
end JSP621.Score.Five
