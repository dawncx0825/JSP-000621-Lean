module

public import Solution
public import JSP621.Rim

/-!
Pass from prescribed savings on actual edges to the local repair test.
Only the Q labels are fixed. The exterior, edge sizes, and universe of
vertices are arbitrary. A trace records all the Q labels on an edge.
-/

@[expose] public section

namespace JSP621.Obstruction

open E757

variable {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
  {g : ℕ → α} {L : Finset (Finset ℕ)}

def traceOn (g : ℕ → α) (E : Finset α) : Finset ℕ :=
  eight.filter fun i => g i ∈ E

theorem trace_image (hg : Set.InjOn g ↑eight) {q : Finset ℕ} (hq : q ⊆ eight) :
    traceOn g (q.image g) = q := by
  ext i
  rw [traceOn, Finset.mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    exact hg (hq hj) hi he ▸ hj
  · intro hi
    exact ⟨hq hi, Finset.mem_image_of_mem _ hi⟩

theorem trace_card (hg : Set.InjOn g ↑eight) (T : Finset α) :
    (traceOn g T).card = (T ∩ eight.image g).card := by
  have him : (traceOn g T).image g = T ∩ eight.image g := by
    ext x
    rw [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
      exact ⟨h, Finset.mem_image_of_mem _ hi⟩
    · rintro ⟨ht, h⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, ht⟩, rfl⟩
  rw [← him]
  symm
  apply Finset.card_image_of_injOn
  apply hg.mono
  exact Finset.coe_subset.mpr (Finset.filter_subset _ _)

private theorem saving_disjoint {E T : Finset α} (ht : T.card < tau H)
    (hc : IsTransversal (H.erase E) T) : Disjoint T E := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy he
  apply ht.not_ge
  apply tau_le_card
  intro F hf
  by_cases hfe : F = E
  · subst F
    exact ⟨y, Finset.mem_inter.mpr ⟨he, hy⟩⟩
  · exact hc _ (Finset.mem_erase.mpr ⟨hfe, hf⟩)

private theorem repaired {E T : Finset α} {R : Finset ℕ}
    (ht : (traceOn g E).Nonempty)
    (htr : ∀ F ∈ H, (traceOn g F).Nonempty → traceOn g F ∈ six ∪ L)
    (hc : IsTransversal (H.erase E) T) (hr : R ∈ completions)
    (hrp : ∀ P ∈ L, P = traceOn g E ∨ (traceOn g T ∩ P).Nonempty →
      (R ∩ P).Nonempty) : IsTransversal H ((T \ eight.image g) ∪ R.image g) := by
  intro F hf
  by_cases hout : (F ∩ (T \ eight.image g)).Nonempty
  · obtain ⟨y, hy⟩ := hout
    obtain ⟨hyf, hyt⟩ := Finset.mem_inter.mp hy
    exact ⟨y, Finset.mem_inter.mpr ⟨hyf, Finset.mem_union_left _ hyt⟩⟩
  by_cases hfe : F = E
  · subst F
    have hm : (traceOn g E ∩ R).Nonempty := by
      rcases Finset.mem_union.mp (htr _ hf ht) with hq | hp
      · exact (Finset.mem_filter.mp hr).2 _ hq
      · rw [Finset.inter_comm]
        exact hrp _ hp (.inl rfl)
    obtain ⟨i, hi⟩ := hm
    obtain ⟨hie, hir⟩ := Finset.mem_inter.mp hi
    exact ⟨g i, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hie).2,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hir)⟩⟩
  · obtain ⟨y, hy⟩ := hc F (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    obtain ⟨hyf, hyt⟩ := Finset.mem_inter.mp hy
    have hyi : y ∈ eight.image g := by
      by_contra h
      exact hout ⟨y, Finset.mem_inter.mpr ⟨hyf, Finset.mem_sdiff.mpr ⟨hyt,h⟩⟩⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyi
    have hit : i ∈ traceOn g T := Finset.mem_filter.mpr ⟨hi,hyt⟩
    have hif : i ∈ traceOn g F := Finset.mem_filter.mpr ⟨hi,hyf⟩
    have hm : (traceOn g F ∩ R).Nonempty := by
      rcases Finset.mem_union.mp (htr _ hf ⟨i,hif⟩) with hq | hp
      · exact (Finset.mem_filter.mp hr).2 _ hq
      · rw [Finset.inter_comm]
        exact hrp _ hp (.inr ⟨i, Finset.mem_inter.mpr ⟨hit,hif⟩⟩)
    obtain ⟨j, hj⟩ := hm
    obtain ⟨hjf, hjr⟩ := Finset.mem_inter.mp hj
    exact ⟨g j, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjf).2,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjr)⟩⟩

/-- A prescribed saving omits E, costs less than an optimum for H, and
contains the specified rim point outside E. -/
def PrescribedSavings (H : Finset (Finset α)) (g : ℕ → α) : Prop :=
  ∀ E ∈ H, ∀ x ∈ rim, g x ∉ E →
    ∃ T : Finset α, g x ∈ T ∧ T.card < tau H ∧ IsTransversal (H.erase E) T

theorem local_of_prescribed (hg : Set.InjOn g ↑eight)
    (hp : RimPartition L) (hq : ∀ q ∈ six, q.image g ∈ H)
    (ha : ∀ P ∈ L, ∃ E ∈ H, traceOn g E = P)
    (htr : ∀ F ∈ H, (traceOn g F).Nonempty → traceOn g F ∈ six ∪ L)
    (hs : PrescribedSavings H g) : LocalSavings L := by
  intro e he x hx
  have qsub : ∀ q ∈ six, q ⊆ eight := by decide +kernel
  have hx' := Finset.mem_sdiff.mp hx
  have hxeight : x ∈ eight := (show rim ⊆ eight by decide) hx'.1
  have hE : ∃ E ∈ H, traceOn g E = e := by
    rcases Finset.mem_union.mp he with h | h
    · exact ⟨_, hq e h, trace_image hg (qsub e h)⟩
    · exact ha e h
  obtain ⟨E, heH, rfl⟩ := hE
  have hne : (traceOn g E).Nonempty := by
    rcases Finset.mem_union.mp he with h | h
    · exact (show ∀ q ∈ six, q.Nonempty by decide +kernel) _ h
    · exact (hp.parts _ h).1
  obtain ⟨T, hxt, hlt, hc⟩ := hs E heH x hx'.1
    (fun h => hx'.2 (Finset.mem_filter.mpr ⟨hxeight,h⟩))
  refine ⟨traceOn g T, ?_, Finset.mem_filter.mpr ⟨hxeight,hxt⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨hi, fun hie =>
      Finset.disjoint_left.mp (saving_disjoint hlt hc) hit (Finset.mem_filter.mp hie).2⟩
  · intro q hmem
    obtain ⟨hneq, hqs⟩ := Finset.mem_erase.mp hmem
    have hne' : q.image g ≠ E := by
      intro h
      exact hneq (by rw [← h, trace_image hg (qsub _ hqs)])
    obtain ⟨y, hy⟩ := hc _ (Finset.mem_erase.mpr ⟨hne', hq _ hqs⟩)
    obtain ⟨hyq, hyt⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyq
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨qsub _ hqs hi, hyt⟩⟩⟩
  · rintro ⟨R, hr, hsize, hrp⟩
    have hcov := repaired hne htr hc hr hrp
    apply hlt.not_ge
    refine (tau_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
    rw [trace_card hg] at hsize
    exact (Nat.add_le_add_left (Finset.card_image_le.trans hsize) _).trans
      (Finset.card_sdiff_add_card_inter _ _).le

/-- In §10.3 all triples internal to the eight labels are ordinary, and
gap at least one rules out eight such triples. We only require this local
consequence of sparsity. -/
theorem single_arms (hg : Set.InjOn g ↑eight)
    (hp : RimPartition L) (hq : ∀ q ∈ six, q.image g ∈ H)
    (ha : ∀ P ∈ L, ∃ E ∈ H, traceOn g E = P)
    (htr : ∀ F ∈ H, (traceOn g F).Nonempty → traceOn g F ∈ six ∪ L)
    (hs : PrescribedSavings H g)
    (hsize : ∀ E ∈ H, E.card ≤ 3)
    (hgap : (H.filter fun E => E ⊆ eight.image g ∧ E.card = 3).card < 8) :
    ∀ P ∈ L, P.card = 1 := by
  rcases hp.dichotomy (local_of_prescribed hg hp hq ha htr hs) with hall | ⟨he,ho⟩
  · exact hall
  let B := insert evens (insert odds six)
  have hB : ∀ e ∈ B, e ⊆ eight ∧ e.card = 3 := by unfold B; decide +kernel
  have hinj : Set.InjOn (Finset.image g) ↑B := by
    intro e he f hf hef
    exact (trace_image hg (hB e he).1).symm.trans
      ((congrArg (traceOn g) hef).trans (trace_image hg (hB f hf).1))
  have hinc : B.image (Finset.image g) ⊆ H.filter (fun E => E ⊆ eight.image g ∧ E.card = 3) := by
    intro E hE
    obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hsub, hcard⟩ := hB e heB
    have hcard' : (e.image g).card = 3 :=
      (Finset.card_image_of_injOn (hg.mono (Finset.coe_subset.mpr hsub))).trans hcard
    refine Finset.mem_filter.mpr ⟨?_, Finset.image_mono _ hsub, hcard'⟩
    by_cases h : e ∈ six
    · exact hq e h
    have hel : e ∈ L := by
      simp only [B, Finset.mem_insert, h, or_false] at heB
      rcases heB with rfl | rfl
      · exact he
      · exact ho
    obtain ⟨F, hf, htrace⟩ := ha e hel
    have hsmall : e.image g ⊆ F := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp (htrace.symm ▸ hi : i ∈ traceOn g F)).2
    exact (Finset.eq_of_subset_of_card_le hsmall ((hsize F hf).trans hcard'.ge)).symm ▸ hf
  have hle := Finset.card_le_card hinc
  rw [Finset.card_image_of_injOn hinj, show B.card = 8 by unfold B; decide +kernel] at hle
  exact (hgap.not_ge hle).elim

end JSP621.Obstruction
