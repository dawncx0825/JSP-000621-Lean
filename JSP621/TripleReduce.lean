module
public import JSP621.TripleRise

/-! Select a critical reduction, distinguishing a possible two-point
demand. Every surviving marked incidence is paid by an old incidence
of the same vertex. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H L C : System α} {P A : Finset (Occ α)}
  {p : Occ α → α} {f j T : Finset α} {δ : ℕ}

local notation "G" => outer H A
local notation "F" => tripleArms H A

structure Reduced (d : Agenda H P A p) (L : System α) (f : Finset α) (δ : ℕ) : Prop where
  sub : L ⊆ G ∪ d.requirements
  cr : Critical L
  gain : tau L = tau G + 1
  short : δ ≤ 1
  paid : δ = 1 → f ∈ L \ G
  pair : f ∈ L \ G → δ = 1 ∧ f.card = 2
  three : ∀ e ∈ L \ G, e ≠ f → e.card = 3

namespace Agenda
variable (d : Agenda H P A p)

theorem bounds (he : T ∈ d.requirements) : 2 ≤ T.card ∧ T.card ≤ 3 ∧ T ⊆ verts H \ mid A := by
  obtain ⟨e,hm,rfl⟩ := mem_image.mp he
  exact ⟨d.lower _ hm,d.three hm,d.inside hm⟩

theorem tax (hs : L ⊆ d.requirements) :
    (F).card + (L.filter (fun e => e.card = 2)).card + amount H A ≤ 6 := by
  have sub : L.filter (fun e => e.card = 2) ⊆
      ((F).filter (fun e => (d.mark e).card = 2)).image d.mark := by
    intro e he
    obtain ⟨he,sz⟩ := mem_filter.mp he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (hs he)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,sz⟩)
  have := (card_le_card sub).trans card_image_le
  have := d.cost
  omega

theorem reduces : ∃ L f δ, Reduced d L f δ := by
  have hn : ∀ e ∈ G ∪ d.requirements, e.Nonempty := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact d.s.st.ha.edges_nonempty _ (d.s.strict.1 he)
    exact card_pos.mp (by have := (d.bounds he).1;omega)
  obtain ⟨L,hs,cost,cr⟩ := critical_increment hn d.high
  have ls : L \ G ⊆ d.requirements := fun _ he =>
    (mem_union.mp (hs (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  let B := (L \ G).filter fun e => e.card = 2
  have size : B.card ≤ 1 := by
    have low : B.card ≤ (F).card := (card_le_card ((filter_subset _ _).trans ls)).trans card_image_le
    have h := d.tax ls
    have := d.s.min_score
    unfold B at *
    omega
  rcases B.eq_empty_or_nonempty with z|n
  · refine ⟨L,∅,0,hs,cr,cost,by decide,by simp,?_,?_⟩
    · intro he
      have := (d.bounds (ls he)).1
      simp at this
    intro e he _
    have := d.bounds (ls he)
    have ne : e.card ≠ 2 := fun eq =>
      notMem_empty _ (z ▸ (show e ∈ B from mem_filter.mpr ⟨he,eq⟩))
    omega
  obtain ⟨f,hf⟩ := n
  obtain ⟨h,sz⟩ := mem_filter.mp hf
  refine ⟨L,f,1,hs,cr,cost,by decide,fun _ => h,fun _ => ⟨rfl,sz⟩,?_⟩
  intro e he ne
  have := d.bounds (ls he)
  have : e.card ≠ 2 := fun eq => ne (card_le_one.mp size _ (mem_filter.mpr ⟨he,eq⟩) _ hf)
  omega

theorem power (hs : L ⊆ d.requirements) (z : α) : deg L z ≤ deg (H \ G) z := by
  choose! pre hp using fun e (he : e ∈ L) => mem_image.mp (hs he)
  have hit : ∀ e ∈ L.filter (z ∈ ·), ∃ i ∈ d.pool (pre e), z ∈ i := by
    intro e he
    obtain ⟨he,hze⟩ := mem_filter.mp he
    obtain ⟨hm,eq⟩ := hp e he
    rw [← eq] at hze
    rcases mem_insert.mp (mem_sdiff.mp hze).1 with eq|hf
    · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),eq.symm ▸ (d.valid _ hm).inEdge⟩
    exact ⟨_,mem_insert_self _ _,hf⟩
  choose! tag ht using hit
  apply card_le_card_of_injOn tag
  · intro e he
    exact mem_filter.mpr ⟨d.pool_sub (hp _ (mem_filter.mp he).1).1 (ht _ he).1,(ht _ he).2⟩
  intro e he i hi eq
  obtain ⟨hm,eqm⟩ := hp e (mem_filter.mp he).1
  obtain ⟨hn,eqn⟩ := hp i (mem_filter.mp hi).1
  by_cases n : pre e = pre i
  · exact eqm.symm.trans ((congrArg _ n).trans eqn)
  exact (disjoint_left.mp (d.pool_dis hm hn n) (ht _ he).1 (eq.symm ▸ (ht _ hi).1)).elim
end Agenda

namespace Reduced
variable {d : Agenda H P A p} (r : Reduced d L f δ)
include r

theorem ls : L \ G ⊆ d.requirements := fun _ he =>
  (mem_union.mp (r.sub (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2

theorem hn : ∀ e ∈ L, e.Nonempty := by
  intro e he
  rcases mem_union.mp (r.sub he) with he|he
  · exact d.s.st.ha.edges_nonempty _ (d.s.strict.1 he)
  exact card_pos.mp (by have := (d.bounds he).1;omega)

theorem live : (L \ G).Nonempty := by
  by_contra! no
  have := tau_mono (d.s.st.ha.mono d.s.strict.1).edges_nonempty
    (sdiff_eq_empty_iff_subset.mp no)
  have := r.gain
  omega

theorem sv : verts L ⊆ verts H \ mid A := by
  intro z hz
  obtain ⟨e,he,hz⟩ := in_verts_iff.mp hz
  rcases mem_union.mp (r.sub he) with he|he
  · exact mem_sdiff.mpr ⟨mem_verts_of_mem (d.s.strict.1 he) hz,
      disjoint_left.mp (mem_filter.mp he).2 hz⟩
  exact (d.bounds he).2.2 hz

theorem away : Disjoint (mid A) (verts L) :=
  disjoint_left.mpr fun _ h m => (mem_sdiff.mp (r.sv m)).2 h

theorem le : (L \ G).card ≤ (F).card := (card_le_card r.ls).trans card_image_le
theorem cap : (F).card + amount H A ≤ 6 := by have := r.le;have := d.cost; omega
theorem max : (F).card ≤ 3 := by have := r.le;have := d.cost;have := d.s.min_score;omega

theorem extra (hf : f ∈ L \ G) : (F).card + amount H A ≤ 5 := by
  have := d.tax r.ls
  have := card_pos.mpr (show ((L \ G).filter fun e => e.card = 2).Nonempty from
    ⟨_,mem_filter.mpr ⟨hf,(r.pair hf).2⟩⟩)
  omega

theorem cnt : 3 * (L \ G).card ≤ (positions (L \ G) (verts H \ mid A)).card + δ := by
  let D := L \ G
  let V := verts H \ mid A
  have eq : (positions D V).card = ∑ e ∈ D, e.card := by
    rw [positions,card_sigma]
    exact sum_congr rfl fun e he => congrArg _ (inter_eq_left.mpr ((d.bounds (r.ls he)).2.2))
  rw [eq]
  by_cases h : f ∈ D
  · rw [← add_sum_erase _ _ h]
    have sub := sum_congr (f := Finset.card) (g := fun _ => 3) (s₁ := D.erase f) rfl
      (fun e he => r.three _ (mem_of_mem_erase he) (mem_erase.mp he).1)
    rw [sub,sum_const,smul_eq_mul,card_erase_of_mem h]
    have := r.pair h
    unfold D at *
    omega
  have he : ∀ e ∈ D, e.card = 3 := fun e he => r.three e he (fun eq => h (eq ▸ he))
  have := sum_congr rfl he
  rw [this,sum_const,smul_eq_mul]
  unfold D
  omega

theorem room : size L + 15 < size H := by
  have n := card_le_card r.sv
  have h := card_sdiff_add_card_eq_card d.s.support
  have m := d.s.mid_card
  have g := d.s.edge_count
  have := card_sdiff_add_card_eq_card d.s.strict.1
  have := card_sdiff_add_card_inter L G
  have := card_le_card (show L ∩ G ⊆ G from inter_subset_right)
  have := r.le
  unfold size
  omega

theorem val_gain :
    2 * value unitCost H + 12 + 4 * ((F).card - (L \ G).card : ℕ) +
    4 * (G \ L).card ≤ 2 * value unitCost L := by
  have := card_le_card r.sv
  have := card_sdiff_add_card_eq_card d.s.support
  have := d.s.mid_card
  have := d.s.edge_count
  have := card_sdiff_add_card_eq_card d.s.strict.1
  have := card_sdiff_add_card_inter L G
  have := card_sdiff_add_card_inter G L
  rw [inter_comm G L] at this
  have := r.le
  have := r.gain
  have := d.s.tau_eq
  rw [ordinary_value,ordinary_value]
  omega
end Reduced
end JSP621.Score
