module
public import JSP621.SharedBudget
public import JSP621.FiveModelSum
public import JSP621.FiveCount

/-! Local charges for the ordinary fold. The frame conditions suffice for both special and exterior pieces. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot fold model low_row model_sub model_inj model_cap special at_most_one)
section
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : SharedFrame N A g)
include a

theorem model_leaf (cl : ClassQ M) (cs : C ⊆ M)
    (sp : (verts C ∩ (top g ∪ bot g)).Nonempty) (no : g 0 ∉ verts C) :
    ¬ Compatible C := by
  obtain ⟨six,low⟩ := model_load a
  have leaf : ∀ x ∈ verts C, deg C x ≤ 1 → ¬ Compatible C := by
    intro x hx hx'
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    exact leaf_not_compatible he xe (cl.1.1.card3 _ (cs he)) fun _ hc xc =>
      card_le_one.mp hx' _ (mem_filter.mpr ⟨hc,xc⟩) _ (mem_filter.mpr ⟨he,xe⟩)
  by_cases bc : bot g ∈ C
  · exact leaf _ (mem_verts_of_mem bc (mem_insert_self _ _)) ((E757.deg_mono cs _).trans six)
  have old : C ⊆ R := by
    intro e he
    have m := cs he
    simp only [model,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact (no (mem_verts_of_mem he (mem_insert_self _ _))).elim
    · exact (bc he).elim
    exact m
  obtain ⟨x,hx⟩ := sp
  obtain ⟨xc,xt⟩ := mem_inter.mp hx
  exact leaf _ xc ((E757.deg_mono old _).trans
    (model_low a (low x xt).1 (fun eq => no (eq ▸ xc))))

theorem model_charge (h : FirstQ H) (sn : size N ≤ size H)
    (cl : ClassQ M) (rob : Robust N) (sub : K ⊆ M) (kc : C ∈ comps K)
    (cr : Critical C) (sp : (verts C ∩ (top g ∪ bot g)).Nonempty) :
    6 * value unitCost C ≤ 2 * ((positions (R \ K) (verts C)).card : ℤ) +
      (if g 0 ∈ verts C then 12 else 6) := by
  have cs := (isClosedIn_of_mem_comps kc).1.trans sub
  have sm : size C < size H := (size_sub cs).trans_lt (by have := size_le a; omega)
  have core := h.smaller C (cl.sub cs) sm C (Subset.refl _) cr
    (component_connected (cl.1.mono sub).edges_nonempty kc)
  obtain ⟨P,hp⟩ := exists_maximizing C C
  let U := P.filter fun b => g 0 ∉ b.2
  let Z := P \ U
  have wz : ∀ b ∈ Z, g 0 ∈ b.2 := by
    intro b hb
    obtain ⟨hb,ne⟩ := mem_sdiff.mp hb
    exact not_not.mp fun no => ne (mem_filter.mpr ⟨hb,no⟩)
  have one : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra ne
    exact disjoint_left.mp (hp.1.2 (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 ne) (wz b hb) (wz c hc)
  let F := fun b : Occ α => positions (R \ K) b.2
  have pay : ∀ b ∈ U, score C b.1 b.2 + 1 ≤ (F b).card := by
    intro b hb
    obtain ⟨hb,no⟩ := mem_filter.mp hb
    exact model_transfer a cl rob sub kc (hp.1.1 b hb) no (hp.2.1 b hb)
  have dis : (U : Set (Occ α)).PairwiseDisjoint Prod.snd := fun _ hb _ hc =>
    hp.1.2 (mem_filter.mp hb).1 (mem_filter.mp hc).1
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ←card_biUnion (disjoint_positions (R \ K) dis)] at agg
  have bound : amount C U + U.card ≤ (positions (R \ K) (verts C)).card := by
    refine agg.trans (card_le_card ?_)
    intro p hp'
    obtain ⟨b,hb,pm⟩ := mem_biUnion.mp hp'
    exact positions_subset _ (hp.1.1 b (mem_filter.mp hb).1).support pm
  have add : amount C Z + amount C U = amount C P := sum_sdiff (filter_subset _ _)
  have : amount C U ≤ 2 * U.card := total_le_twice C U Prod.fst Prod.snd
  have : amount C Z ≤ 2 * Z.card := total_le_twice C Z Prod.fst Prod.snd
  have alt := (core P hp).1
  unfold excess at alt
  split
  · rcases alt with alt | ⟨alt,-⟩ <;> omega
  rename_i no
  have eq : Z = ∅ := eq_empty_of_forall_notMem fun b hb =>
    no ((hp.1.1 b (mem_sdiff.mp hb).1).support (wz b hb))
  have := card_eq_zero.mpr eq
  have := alt.resolve_right fun t => model_leaf a cl cs sp no t.2.2
  omega
end

section
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
variable (a : SharedFrame N A g)
include a

theorem model_side (cs : C ⊆ M) (no : ¬ (verts C ∩ (top g ∪ bot g)).Nonempty) :
    C ⊆ N \ A ∧ Disjoint (verts C) (verts A) := by
  have avoid : ∀ x ∈ verts C, x ∉ top g ∪ bot g :=
    fun _ hx h => no ⟨_,mem_inter.mpr ⟨hx,h⟩⟩
  have cr : C ⊆ R := by
    intro e he
    have m := cs he
    simp only [model,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [top])).elim
    · exact (avoid _ (mem_verts_of_mem he (mem_insert_self _ _)) (by simp [bot])).elim
    exact m
  refine ⟨fun _ he => original_edge (cr he) (fun hv =>
    avoid _ (mem_verts_of_mem he hv) (by simp [top])),disjoint_left.mpr ?_⟩
  intro x xc xa
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (verts five).image g by
    rw [a.label.support];exact xa)
  have ne : i ≠ 3 := by
    rintro rfl
    have xv := verts_mono cr xc
    have hx := mem_verts_of_deg_pos (show 0 < deg (N \ A) (g 0) by
      rw [a.arm_deg (by decide)];decide)
    rw [support hx (pair_ne a (by decide) (by decide) (by decide))] at xv
    exact (mem_erase.mp xv).1 rfl
  have im : i ∈ ({0,1,2} ∪ {6,4,5} : Finset ℕ) :=
    (show (verts five).erase 3 ⊆ ({0,1,2} ∪ {6,4,5} : Finset ℕ) by decide) (mem_erase.mpr ⟨ne,hi⟩)
  apply avoid _ xc
  simpa only [top,bot,image_union,image_insert,image_singleton] using mem_image_of_mem g im

theorem model_proper (cs : C ⊆ N \ A) : C ⊂ N := by
  have ed := a.label.edge (show {6,0,1} ∈ five by decide)
  exact ⟨cs.trans sdiff_subset,fun h => (mem_sdiff.mp (cs (h (a.sub ed)))).2 ed⟩

theorem model_link (kc : C ∈ comps K) (dis : Disjoint (verts C) (verts A))
    {e : Finset α} (he : e ∈ links N C) :
    e ∈ N \ A ∧ e.image (fold g) ∈ R \ K := by
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨xe,xc⟩ := mem_inter.mp hx
  have xa := disjoint_left.mp dis xc
  have en : e ∈ N \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h => xa (mem_verts_of_mem h xe)⟩
  have ne : x ≠ g 3 := fun eq => xa (eq.symm ▸ a.label.vertex (by decide))
  have xv : x ∈ e.image (fold g) := mem_image.mpr ⟨x,xe,ite_eq_right ne⟩
  refine ⟨en,mem_sdiff.mpr ⟨mem_image_of_mem _ en,fun ek => ?_⟩⟩
  have ec := (isClosedIn_of_mem_comps kc).2 _ ek (not_disjoint_iff.mpr ⟨x,xv,xc⟩)
  have eq : e.image (fold g) = e := by
    have fix : ∀ y ∈ e, fold g y = id y := by
      intro y hy
      apply ite_eq_right
      intro eq
      have hm : g 0 ∈ e.image (fold g) := mem_image.mpr ⟨y,hy,ite_eq_left eq⟩
      exact disjoint_left.mp dis (mem_verts_of_mem ec hm) (a.label.vertex (by decide))
    exact (image_congr fix).trans image_id
  exact (mem_sdiff.mp he).2 (eq ▸ ec)

theorem model_pos (cl : ClassQ M) (kc : C ∈ comps K) (dis : Disjoint (verts C) (verts A)) :
    (incidences N C).card ≤ (positions (R \ K) (verts C)).card := by
  have see : ∀ p ∈ incidences N C, p.1 ∈ N \ A ∧ p.1.image (fold g) ∈ R \ K := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    exact model_link a kc dis (mem_filter.mpr ⟨he,p.2,hx⟩)
  apply card_le_card_of_injOn (fun p => ⟨p.1.image (fold g),p.2⟩)
  · intro p hp
    obtain ⟨xe,xc⟩ := mem_inter.mp (mem_sigma.mp (show p ∈ incidences N C from hp)).2
    have ne : p.2 ≠ g 3 := fun eq =>
      disjoint_left.mp dis xc (eq.symm ▸ a.label.vertex (by decide))
    exact mem_sigma.mpr ⟨(see p hp).2,mem_inter.mpr
      ⟨mem_image.mpr ⟨p.2,xe,ite_eq_right ne⟩,xc⟩⟩
  rintro ⟨e,x⟩ hp ⟨f,y⟩ hq eq
  have eqe : e = f := model_inj (model_old_linear a) (cl.sub model_sub).1.1
    (see _ hp).1 (see _ hq).1 (congrArg Sigma.fst eq)
  have eqx : x = y := congrArg (fun p : Σ _ : Finset α, α => p.2) eq
  rw [eqe,eqx]

theorem model_slots (cl : ClassQ M) (sub : K ⊆ M)
    (P : Finset (System α)) (cp : P ⊆ comps K)
    (no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty)
    (c : System α → ℕ) (slots : ∀ C ∈ P, Slots N C (c C)) :
    (∑ C ∈ P, c C) ≤ (R \ K).card - 1 := by
  rcases P.eq_empty_or_nonempty with pe|ne
  · rw [pe,sum_empty]
    exact Nat.zero_le _
  have side : ∀ C ∈ P, C ⊆ N \ A ∧ Disjoint (verts C) (verts A) := fun _ hc =>
    model_side a ((isClosedIn_of_mem_comps (cp hc)).1.trans sub) (no _ hc)
  have strict := strict_matching a.co
    (fun _ he => card_pos.mp (by rw [a.lin.card3 _ he];decide)) a.crit _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (cp hc),model_proper a (side _ hc).1⟩)
    (fun _ hc _ hb => disjoint_verts_of_comps (cp hc) (cp hb))
    (fun _ hc => (slots _ hc).capacity)
  have see : ∀ e ∈ P.biUnion (links N), e ∈ N \ A ∧ e.image (fold g) ∈ R \ K := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    exact model_link a (cp hc) (side C hc).2 ec
  have bound : (P.biUnion (links N)).card ≤ (R \ K).card := by
    exact card_le_card_of_injOn (image (fold g)) (fun e he => (see e he).2)
      (fun _ he _ hf => model_inj (model_old_linear a) (cl.sub model_sub).1.1
        (see _ he).1 (see _ hf).1)
  omega
end

section
variable {α : Type*} [DecidableEq α] {H N A K : System α} {g : ℕ → α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g
theorem model_sum (a : SharedFrame N A g) (h : FirstQ H) (sn : size N ≤ size H)
    (cl : ClassQ M) (_sr : ClassQ (N \ A)) (rob : Robust N) (sub : K ⊆ M)
    (ck : Critical K) :
    6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 6 + 6 * ((R \ K).card : ℤ) +
      3 * (((R \ K).card - 1 : ℕ) : ℤ) ∧
    ((R \ K).card = 1 → 6 * value unitCost K = 6 * ((special g K).card : ℤ) + 12 →
      ∃ C ∈ comps K, ∀ e ∈ R \ K, e ⊆ verts C) := by
  have kn := (cl.1.mono sub).edges_nonempty
  let P := comps K \ special g K
  have sp : special g K ⊆ comps K := filter_subset _ _
  have cp : P ⊆ comps K := sdiff_subset
  have no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty :=
    fun _ h p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨cp h,p⟩)
  have piece : ∀ C ∈ comps K, ∃ k : ℕ, (C ∈ P → Slots N C k) ∧
      (C ∈ special g K → k = 2) ∧
      6 * value unitCost C ≤ 2 * ((positions (R \ K) (verts C)).card : ℤ) +
        3 * k + (if g 0 ∈ verts C then 6 else 0) := by
    intro C hc
    by_cases sc : C ∈ special g K
    · refine ⟨2,fun h => ((mem_sdiff.mp h).2 sc).elim,fun _ => rfl,?_⟩
      have b := model_charge a h sn cl rob sub hc (ck.component kn hc) (mem_filter.mp sc).2
      by_cases hz : g 0 ∈ verts C <;> simp [hz] at b ⊢ <;> omega
    have cs := (isClosedIn_of_mem_comps hc).1.trans sub
    obtain ⟨cd,dis⟩ := model_side a cs (no C (mem_sdiff.mpr ⟨hc,sc⟩))
    obtain ⟨k,_,slots,le⟩ := exterior_charge h a.lin a.crit a.co rob sn
      (cl.sub cs) (model_proper a cd) (ck.component kn hc) (component_connected kn hc)
    refine ⟨k,fun _ => slots,fun h => (sc h).elim,?_⟩
    have := model_pos a cl hc dis
    split <;> omega
  choose! c data using piece
  have side := model_slots a cl sub P cp no c (fun _ hc => (data _ (cp hc)).1 hc)
  have total : (∑ C ∈ P, c C) + (special g K).card * 2 = ∑ C ∈ comps K, c C := by
    have eq : (∑ C ∈ special g K, c C) = (special g K).card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ special g K, c C = 2 from fun C hc =>
        (data _ (sp hc)).2.1 hc),sum_const,smul_eq_mul]
    rw [← eq]
    exact sum_sdiff sp
  have uni := at_most_one (P := comps K) (U := verts) (fun _ hc _ hb ne =>
    disjoint_verts_of_comps hc hb ne) (g 0)
  have ceil : (∑ C ∈ comps K, c C) ≤ (R \ K).card - 1 + (special g K).card * 2 :=
    total.ge.trans (Nat.add_le_add_right side _)
  constructor
  · have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2.2)
    simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
      ← sum_filter,sum_const,nsmul_eq_mul] at agg
    have cap := model_cap (K := K) cl
    omega
  intro one high
  by_contra neg
  obtain ⟨e,only⟩ := card_eq_one.mp one
  have em : e ∈ R \ K := only.symm ▸ mem_singleton_self _
  have card := cl.1.1.card3 e (model_sub (mem_sdiff.mp em).1)
  have small : ∀ C ∈ comps K, 6 * value unitCost C ≤
      3 * (c C : ℤ) + (if g 0 ∈ verts C then 6 else 0) := by
    intro C hc
    have le := (data C hc).2.2
    have fees : (positions (R \ K) (verts C)).card ≤ 2 := by
      rw [only,positions,card_sigma,sum_singleton]
      by_contra! big
      have eq := eq_of_subset_of_card_le (show e ∩ verts C ⊆ e from inter_subset_left)
        (by omega)
      refine neg ⟨C,hc,fun f hf => ?_⟩
      rw [only,mem_singleton] at hf
      rw [hf,←eq]
      exact inter_subset_right
    by_cases sc : C ∈ special g K
    · have := (data C hc).2.1 sc
      by_cases hz : g 0 ∈ verts C <;> simp [hz] at le ⊢ <;> omega
    have low := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (show C ∈ P from
      mem_sdiff.mpr ⟨hc,sc⟩)
    by_cases hz : g 0 ∈ verts C <;> simp [hz] at le ⊢ <;> omega
  have agg := sum_le_sum small
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum,
    ← sum_filter,sum_const,nsmul_eq_mul] at agg
  omega
end

end JSP621.Score.SharedFrame
