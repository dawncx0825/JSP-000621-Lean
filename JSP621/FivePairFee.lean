module
public import JSP621.FivePairTouch
public import JSP621.FiveBudget

/-! Exterior accounting for the pair replacement. The old edge
through port 3 and its replacement share the common contact. Only
the other off-point and removed triples are available for charging. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N A K C B : System α} {g : ℕ → α} {w u v : α}
  {b : Occ α} {I : Finset α}

def pairR (N A : System α) (g : ℕ → α) (w : α) :=
  insert {g 3,g 0,w} (del (N \ A) {g 0,g 3})

noncomputable def special (g : ℕ → α) (K : System α) :=
  (comps K).filter fun C => (verts C ∩ (top g ∪ bot g)).Nonempty

def fee (R K : System α) (v : α) (I : Finset α) :=
  (positions (R \ K) I).card + (I ∩ {v}).card

theorem fee_sum {β : Type*} {P : Finset β} {U : β → Finset α}
    (R K : System α) (v : α) (dis : (P : Set β).PairwiseDisjoint U) :
    ∑ b ∈ P, fee R K v (U b) = fee R K v (P.biUnion U) := by
  have d : (P : Set β).PairwiseDisjoint (fun b => U b ∩ {v}) :=
    fun _ hb _ hc ne => (dis hb hc ne).mono inter_subset_left inter_subset_left
  have e : P.biUnion (fun b => U b ∩ {v}) = P.biUnion U ∩ {v} := by
    ext x
    simp only [mem_inter,mem_biUnion]
    aesop
  have f : P.biUnion (fun b => positions (R \ K) (U b)) = positions (R \ K) (P.biUnion U) := by
    ext x
    simp only [mem_biUnion,positions,mem_sigma,mem_inter]
    aesop
  unfold fee
  rw [sum_add_distrib,← card_biUnion d,← card_biUnion (disjoint_positions _ dis),e,f]

theorem fee_mono {R K : System α} {U : System α} (v : α) (sub : I ⊆ verts U) :
    fee R K v I ≤ fee R K v (verts U) :=
  Nat.add_le_add (card_le_card (positions_subset _ sub))
    (card_le_card (inter_subset_inter sub (Subset.refl _)))

local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)

theorem pairR_sub : R ⊆ M := fun _ he => mem_insert_of_mem (mem_insert_of_mem he)

theorem fee_transfer (hl : {g 3,w,v} ∈ N \ A) (a : FiveFrame N A g)
    (_hw : w ∉ verts A) (kc : C ∈ comps K) (out : Disjoint I (verts A)) (vc : I ⊆ verts C)
    (sb : B ⊆ C) (bd : B ⊆ D) :
    (positions (J \ B) I).card ≤ (positions (C \ B) I).card + fee R K v I := by
  have dj : D ⊆ J := by
    intro e he
    obtain ⟨he,ne⟩ := mem_filter.mp he
    exact mem_del_of_not_mem (mem_sdiff.mp he).1
      (fun h => disjoint_left.mp ne h (mem_insert_self _ _))
  have dr : D ⊆ R := subset_insert _ _
  have rd : Q ∉ D := fun h =>
    disjoint_left.mp (mem_filter.mp h).2 (mem_insert_self _ _) (by simp)
  have pos : positions J I ⊆ positions D I ∪ positions {{g 3,w,v}} I := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    obtain ⟨en,no⟩ := mem_filter.mp he
    have na : p.1 ∈ N \ A := mem_sdiff.mpr ⟨en,fun h =>
      disjoint_left.mp out (mem_inter.mp hx).2 (mem_verts_of_mem h (mem_inter.mp hx).1)⟩
    by_cases three : g 3 ∈ p.1
    · have eq := (a.arm (i := 3) (by decide)).unique ⟨na,three⟩ ⟨hl,by simp⟩
      exact mem_union_right _ (mem_sigma.mpr ⟨mem_singleton.mpr eq,hx⟩)
    refine mem_union_left _ (mem_sigma.mpr ⟨mem_filter.mpr ⟨na,disjoint_right.mpr ?_⟩,hx⟩)
    intro z hz ze
    rcases mem_insert.mp hz with rfl|e
    · exact disjoint_left.mp no ze (mem_singleton_self _)
    exact three (mem_singleton.mp e ▸ ze)
  have cnt : (positions J I).card ≤ (positions R I).card + (I ∩ {v}).card := by
    have bound := (card_le_card pos).trans (card_union_le _ _)
    have sub : ({g 3,w,v} : Finset α) ∩ I ⊆ (Q ∩ I) ∪ (I ∩ {v}) := by
      intro x hx
      simp only [mem_inter,mem_insert,mem_singleton,mem_union] at hx ⊢
      tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    unfold pairR positions at *
    simp only [card_sigma,sum_singleton,sum_insert rd] at *
    omega
  have paid : positions R I ⊆ positions C I ∪ positions (R \ K) I := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    by_cases k : p.1 ∈ K
    · exact mem_union_left _ (mem_sigma.mpr ⟨(isClosedIn_of_mem_comps kc).2 _ k
        (not_disjoint_iff.mpr ⟨_,(mem_inter.mp hx).1,vc (mem_inter.mp hx).2⟩),hx⟩)
    exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,k⟩,hx⟩)
  have := (card_le_card paid).trans (card_union_le _ _)
  have := pos_cut sb I
  have := pos_cut (bd.trans dj) I
  unfold fee
  omega

variable (a : FiveFrame N A g)
include a

theorem low_at {x : α} (hx : x ∈ verts A) : deg (N \ A) x ≤ 1 := by
  have := split_degree a.sub x
  have cp : Copy A := ⟨five,by simp,g,a.label⟩
  have := cp.low x hx
  have := a.cub x hx
  omega

theorem old_clear (h : Valid M M b) (old : b.1 ⊆ D) : Disjoint b.2 (verts A) := by
  apply disjoint_left.mpr
  intro x hx ha
  have high := (show Valid M b.1 b from ⟨h.1,Subset.refl _,h.2.2⟩).degree hx
  have := (E757.deg_mono (old.trans (del_subset _ _)) x).trans (low_at a ha)
  omega

theorem pair_side (hh : C ⊆ M) (no : ¬ (verts C ∩ (top g ∪ bot g)).Nonempty) :
    C ⊆ D ∧ Disjoint (verts C) (verts A) := by
  have avoid : ∀ x ∈ verts C, x ∉ top g ∪ bot g :=
    fun _ hx h => no ⟨_,mem_inter.mpr ⟨hx,h⟩⟩
  have sub : C ⊆ D := by
    intro e he
    have m := hh he
    simp only [pair,mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [top])).elim
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [bot])).elim
    · exact (avoid _ (mem_verts_of_mem he (show g 0 ∈ Q by simp)) (by simp [top])).elim
    exact m
  refine ⟨sub,disjoint_left.mpr ?_⟩
  intro x xc xa
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by
    rw [a.label.support];exact xa)
  have ne : i ≠ 3 := fun eq => disjoint_left.mp (disjoint_verts_del _ _)
    (verts_mono sub xc) (by simp [eq])
  have im : i ∈ ({0,1,2} ∪ {6,4,5} : Finset ℕ) :=
    (show (verts five).erase 3 ⊆ ({0,1,2} ∪ {6,4,5} : Finset ℕ) by decide) (mem_erase.mpr ⟨ne,hi⟩)
  apply avoid _ xc
  simpa only [top,bot,image_union,image_insert,image_singleton] using mem_image_of_mem g im

omit a in
theorem pair_to_del : D ⊆ J := by
  intro e he
  obtain ⟨he,ne⟩ := mem_filter.mp he
  exact mem_del_of_not_mem (mem_sdiff.mp he).1
    (fun h => disjoint_left.mp ne h (mem_insert_self _ _))

omit a in
theorem total_fee (cl : ClassQ M) :
    ∑ C ∈ comps K, fee R K v (verts C) ≤ 1 + 3 * (R \ K).card := by
  have dis : (comps K : Set (System α)).PairwiseDisjoint verts :=
    fun _ hc _ hb ne => disjoint_verts_of_comps hc hb ne
  rw [fee_sum _ _ _ dis,fee,positions,card_sigma]
  let U := (comps K).biUnion verts
  have cnt : ∑ e ∈ R \ K, (e ∩ U).card ≤ ∑ _e ∈ R \ K, 3 :=
    sum_le_sum fun e he => (card_le_card inter_subset_left).trans
      (cl.1.1.card3 e (pairR_sub (mem_sdiff.mp he).1)).le
  have endpt : (U ∩ {v}).card ≤ 1 :=
    (card_le_card inter_subset_right).trans (card_singleton v).le
  rw [add_comm]
  exact Nat.add_le_add endpt (by simpa [mul_comm] using cnt)

theorem pair_leaf (hw : w ∉ verts A) (cl : ClassQ M) (cs : C ⊆ M)
    (arm : (verts C ∩ (top g ∪ bot g)).Nonempty) : ¬ Compatible C := by
  obtain ⟨_,_,low6,low3,only,-⟩ := pair_load a hw
  have leaf : ∀ x ∈ verts C, deg C x ≤ 1 → ¬ Compatible C := by
    intro x hx hx'
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact leaf_not_compatible he xe (cl.1.1.card3 _ (cs he)) fun _ hc xc =>
      card_le_one.mp hx' _ (mem_filter.mpr ⟨hc,xc⟩) _ (mem_filter.mpr ⟨he,xe⟩)
  by_cases bc : bot g ∈ C
  · exact leaf _ (mem_verts_of_mem bc (mem_insert_self _ _)) ((E757.deg_mono cs _).trans low6)
  by_cases qc : Q ∈ C
  · exact leaf _ (mem_verts_of_mem qc (mem_insert_self _ _)) ((E757.deg_mono cs _).trans low3)
  by_cases tc : top g ∈ C
  · exact leaf_not_compatible tc (mem_insert_self _ _) (cl.1.1.card3 _ (cs tc)) fun _ he ze =>
      (only _ (cs he) ze).resolve_right fun eq => qc (eq ▸ he)
  have old : C ⊆ D := by
    intro e he
    exact (mem_insert.mp ((mem_insert.mp ((mem_insert.mp (cs he)).resolve_left fun eq =>
      tc (by rw [eq] at he;exact he))).resolve_left fun eq => bc (by rw [eq] at he;exact he))).resolve_left fun eq => qc (by rw [eq] at he;exact he)
  obtain ⟨z,hz⟩ := arm
  have za : z ∈ verts A := by
    rw [← a.label.support]
    have sub : ({0,1,2} ∪ {6,4,5} : Finset ℕ) ⊆ verts five := by decide
    apply image_mono g sub
    simpa only [top,bot,image_union,image_insert,image_singleton] using (mem_inter.mp hz).2
  exact leaf z (mem_inter.mp hz).1 ((E757.deg_mono (old.trans (del_subset _ _)) z).trans (low_at a za))

theorem pair_payment (hw : w ∉ verts A) (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (rob : Robust J) (kc : C ∈ comps K) (cs : C ⊆ M)
    (hv : Valid M C b) (ps : 0 < score C b.1 b.2) (c : ℕ)
    (one : score C b.1 b.2 = 1 → 3 ≤ c)
    (two : 2 ≤ (R \ K).card → 2 ≤ c) :
    3 * score C b.1 b.2 ≤ 2 * fee R K v b.2 + (if g 0 ∈ b.2 then c else 0) := by
  have vb := hv.mono cs
  by_cases old : b.1 ⊆ D
  · have bj := old.trans pair_to_del
    have lo := rob b ⟨bj,bj,hv.2.2⟩
    have pos := fee_transfer hl a hw kc (old_clear a vb old) hv.support hv.2.1 old
    unfold score at ps ⊢
    omega
  rw [ite_eq_left (pair_touch a hw vb old)]
  by_cases s : score C b.1 b.2 = 1
  · have := one s
    omega
  have sub : positions (K \ b.1) b.2 ⊆ positions (C \ b.1) b.2 := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨(isClosedIn_of_mem_comps kc).2 _ (mem_sdiff.mp he).1
      (not_disjoint_iff.mpr ⟨_,(mem_inter.mp hx).1,hv.support (mem_inter.mp hx).2⟩),
      (mem_sdiff.mp he).2⟩,hx⟩
  have sk : score K b.1 b.2 = 2 := by
    have := card_le_card sub
    unfold score at s ps ⊢
    omega
  obtain ⟨ed,po⟩ := pair_drop a hw hf hl vb old (hv.2.1.trans (isClosedIn_of_mem_comps kc).1) sk
  have dr : D \ K ⊆ R \ K := sdiff_subset_sdiff (subset_insert _ _) (Subset.refl K)
  have hi := two (ed.trans (card_le_card dr))
  have pos : positions (D \ K) b.2 ⊆ positions (R \ K) b.2 := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨dr he,hx⟩
  have := po.trans (card_le_card pos)
  unfold fee score
  omega

end JSP621.Score.Five
