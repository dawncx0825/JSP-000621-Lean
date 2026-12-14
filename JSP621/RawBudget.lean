module
public import JSP621.RawSlots
public import JSP621.RawSplit

/-!
When both original arms survive, separating their components and
saturating the side capacity would save two points on the exterior.
The resulting strict inequality also accounts for the empty side family.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {G H K O : System α}
  {a b : Occ α} {f j : Finset α} {u v x y p q : α}

private theorem raw_budget_of_slots (gh : G ⊆ H)
    (hne : ∀ e ∈ K, e.Nonempty) (ck : Critical K) (ht : tau K = tau G + 1)
    (ha : f ∈ K) (hb : j ∈ K) (nf : f ∉ G) (nj : j ∉ G)
    (c : System α → ℕ) (hsp : ∀ C ∈ comps K, (f ∈ C ∨ j ∈ C) → c C = 2)
    (hside : ∀ C ∈ comps K, f ∉ C → j ∉ C → Slots H C (c C))
    (hslots : ∀ P ⊆ comps K, (∀ C ∈ P, f ∉ C ∧ j ∉ C) →
      (∑ C ∈ P, c C) ≤ (P.biUnion (links G)).card + 1) :
    (∑ C ∈ comps K, c C) < 4 + (G \ K).card +
      ((comps K).filter fun C => f ∉ C ∧ j ∉ C).card := by
  let P := (comps K).filter fun C => f ∉ C ∧ j ∉ C
  let U := comps K \ P
  have hp : P ⊆ comps K := filter_subset _ _
  have side : ∀ C ∈ P, f ∉ C ∧ j ∉ C := fun _ h => (mem_filter.mp h).2
  have special : ∀ C ∈ U, f ∈ C ∨ j ∈ C := by
    intro C hc
    obtain ⟨hc,no⟩ := mem_sdiff.mp hc
    by_contra h
    exact no (mem_filter.mpr ⟨hc,not_or.mp h⟩)
  have usub : U ⊆ comps K := sdiff_subset
  have unique : ∀ e, ((comps K).filter (e ∈ ·)).card ≤ 1 := by
    intro e
    apply card_le_one.mpr
    intro C hc D hd
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    obtain ⟨hd,ed⟩ := mem_filter.mp hd
    by_contra ne
    exact disjoint_left.mp (disjoint_of_comps hne hc hd ne) ec ed
  have cu : U.card ≤ 2 := by
    have split : U ⊆ (comps K).filter (f ∈ ·) ∪ (comps K).filter (j ∈ ·) := by
      intro C hc
      exact mem_union.mpr ((special C hc).imp (fun h => mem_filter.mpr ⟨usub hc,h⟩)
        (fun h => mem_filter.mpr ⟨usub hc,h⟩))
    exact ((card_le_card split).trans (card_union_le _ _)).trans
      (Nat.add_le_add (unique _) (unique _))
  have total : U.card * 2 + (∑ C ∈ P, c C) = ∑ C ∈ comps K, c C := by
    have hu : (∑ C ∈ U, c C) = U.card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ U, c C = 2 from fun C h =>
        hsp C (usub h) (special C h)),sum_const,smul_eq_mul]
    rw [← hu]
    exact sum_sdiff hp
  have cap := hslots P hp side
  have sub : P.biUnion (links G) ⊆ G \ K :=
    (biUnion_subset_biUnion_of_subset_left (links G) hp).trans (surviving_links G K)
  have bound := card_le_card sub
  change _ < _ + P.card
  by_contra! bad
  have sep : ∀ C ∈ comps K, f ∈ C → j ∉ C := by
    intro C hc fc jc
    have only : U ⊆ {C} := by
      intro D hd
      apply mem_singleton.mpr
      by_contra ne
      have dis := disjoint_left.mp (disjoint_of_comps hne (usub hd) hc ne)
      exact (special D hd).elim (fun fd => dis fd fc) (fun jd => dis jd jc)
    have := card_le_card only
    rw [card_singleton] at this
    omega
  have all : P.biUnion (links G) = G \ K := by
    apply eq_of_subset_of_card_le sub
    rcases P.eq_empty_or_nonempty with h|h
    · have z : (∑ C ∈ P, c C) = 0 := by rw [h,sum_empty]
      omega
    have := h.card_pos
    omega
  apply raw_split hne ck ht ha hb nf nj sep
  · intro e he
    rw [← all] at he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    exact ⟨C,hp hc,(side C hc).1,(side C hc).2,ec⟩
  intro C hc fc jc
  have cp : C ∈ P := mem_filter.mpr ⟨hc,fc,jc⟩
  have ep : P = {C} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr cp)
    (by rw [card_singleton];omega)).symm
  have links_sub : links G C ⊆ links H C := by
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨sdiff_subset_sdiff gh (Subset.refl _) he,h⟩
  apply (hside C hc fc jc).capacity _ links_sub
  have same : (∑ D ∈ P, c D) = c C := by rw [ep,sum_singleton]
  have link_le : (links G C).card ≤ (G \ K).card := card_le_card
    (fun _ he => sub (mem_biUnion.mpr ⟨C,cp,he⟩))
  omega

theorem raw_budget (s : Blocked O H a b f j u v x y)
    (r : Replacement H a b f j u v p q) (h3 : ∀ e ∈ H, e.card = 3)
    (hc : Connected H) (hn : ∀ e ∈ H, e.Nonempty) (cr : Critical H)
    (hk : K ⊆ replaceTwo H a b f j) (ht : tau K = tau (replaceTwo H a b f j))
    (ck : Critical K) (ha : f ∈ K) (hb : j ∈ K) (c : System α → ℕ)
    (hsp : ∀ C ∈ comps K, (f ∈ C ∨ j ∈ C) → c C = 2)
    (hside : ∀ C ∈ comps K, f ∉ C → j ∉ C → Slots H C (c C)) :
    (∑ C ∈ comps K, c C) < 4 + (exterior H a b \ K).card +
      ((comps K).filter fun C => f ∉ C ∧ j ∉ C).card := by
  have kn : ∀ e ∈ K, e.Nonempty := fun e he => hn e ((r.raw_sub s h3).1 (hk he))
  refine raw_budget_of_slots (del_subset H _) kn ck (ht.trans (r.raw_tau s h3)) ha hb
    (mem_sdiff.mp r.outsideA).2 (mem_sdiff.mp r.outsideB).2 c hsp hside ?_
  intro P hp hs
  exact raw_slots s r h3 hc hn cr hk ha hb hp hs c
    (fun C h => hside C (hp h) (hs C h).1 (hs C h).2)

end JSP621.Score
