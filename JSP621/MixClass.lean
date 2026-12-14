module
public import JSP621.LeafClass

/-!
A mixed triple can only complete a forbidden configuration if its marked
pair has a short alternative connection. In the five-edge configuration,
the two bridges in the exceptional case both meet the inserted edge.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {G : System α} {T : Finset α} {z t : α}

private def spokes : System (Fin 7) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}

private def ring : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

private abbrev paths (R : System α) : Prop :=
  ∀ A ∈ R, ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
    ∃ e ∈ R.erase A, u ∈ e ∧ ∃ f ∈ R.erase A, v ∈ f ∧
      ((e ∩ f).Nonempty ∨
       ∃ j ∈ R.erase A, (e ∩ j).Nonempty ∧ (f ∩ j).Nonempty ∧ (j ∩ A).Nonempty ∧
       ∃ k ∈ R.erase A, (e ∩ k).Nonempty ∧ (f ∩ k).Nonempty ∧ (k ∩ A).Nonempty ∧ j ≠ k)

set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem spokes_paths : paths spokes := by decide +kernel
private theorem ring_paths : paths ring := by decide +kernel

private abbrev apart (G : System α) (T : Finset α) (z t : α) :=
  ∀ e ∈ G, z ∈ e → ∀ f ∈ G, t ∈ f → Disjoint e f ∧
    ∀ j ∈ G, ¬ Disjoint e j → ¬ Disjoint f j → ¬ Disjoint j T →
    ∀ k ∈ G, ¬ Disjoint e k → ¬ Disjoint f k → ¬ Disjoint k T → j = k

private theorem old_edges {n : ℕ} {R : System (Fin n)} {g : Fin n → α}
    (tab : paths R) (hz : z ∈ T) (ht : t ∈ T) (ne : z ≠ t) (far : apart G T z t)
    (hg : Function.Injective g) (all : ∀ a ∈ R, a.image g ∈ insert T G) :
    ∀ a ∈ R, a.image g ∈ G := by
  intro A ha
  apply (mem_insert.mp (all A ha)).resolve_left
  intro eq
  subst T
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  have old : ∀ a ∈ R.erase A, a.image g ∈ G := by
    intro a h
    obtain ⟨na,ar⟩ := mem_erase.mp h
    exact (mem_insert.mp (all a ar)).resolve_left (fun h => na (image_injective hg h))
  have meet : ∀ {a b : Finset (Fin n)}, (a ∩ b).Nonempty → ¬ Disjoint (a.image g) (b.image g) := by
    rintro a b ⟨w,hw⟩
    exact not_disjoint_iff.mpr ⟨g w,mem_image_of_mem _ (mem_inter.mp hw).1,
      mem_image_of_mem _ (mem_inter.mp hw).2⟩
  obtain ⟨e,he,ue,f,hf,vf,alt⟩ := tab A ha u hu v hv (fun h => ne (congrArg g h))
  obtain ⟨dis,uniq⟩ := far _ (old e he) (mem_image_of_mem _ ue) _ (old f hf) (mem_image_of_mem _ vf)
  rcases alt with h|⟨j,hj,ej,fj,ja,k,hk,ek,fk,ka,jk⟩
  · exact meet h dis
  exact jk (image_injective hg (uniq _ (old j hj) (meet ej) (meet fj) (meet ja)
    _ (old k hk) (meet ek) (meet fk) (meet ka)))

theorem mix_class_weak (hc : ClassQ G) (hT : T.card = 3)
    (lin : ∀ e ∈ G, (e ∩ T).card ≤ 1)
    (hz : z ∈ T) (ht : t ∈ T) (ne : z ≠ t)
    (far : ∀ e ∈ G, z ∈ e → ∀ f ∈ G, t ∈ f → Disjoint e f ∧
      ∀ j ∈ G, ¬ Disjoint e j → ¬ Disjoint f j → ¬ Disjoint j T →
      ∀ k ∈ G, ¬ Disjoint e k → ¬ Disjoint f k → ¬ Disjoint k T → j = k) :
    InA (insert T G) ∧ QFree (insert T G) := by
  refine ⟨⟨IsL3_insert hc.1.1 hT lin,?_⟩,?_⟩
  · rintro g hg ⟨h0,h1,h2,h3,h4⟩
    have all : ∀ e ∈ spokes, e.image g ∈ insert T G := by
      intro e he
      simp only [spokes,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;>
        simp only [image_insert,image_singleton] <;> assumption
    have old := old_edges spokes_paths hz ht ne far hg all
    apply hc.1.2 g hg
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [image_insert,image_singleton] using old {0,1,2} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,3,4} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,5,6} (by decide)
    · simpa only [image_insert,image_singleton] using old {1,3,5} (by decide)
    · simpa only [image_insert,image_singleton] using old {2,4,6} (by decide)
  rintro g hg ⟨h0,h1,h2,h3,h4,h5⟩
  have all : ∀ e ∈ ring, e.image g ∈ insert T G := by
    intro e he
    simp only [ring,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  have old := old_edges ring_paths hz ht ne far hg all
  apply hc.2.2 g hg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {6,0,1} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,2,3} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,4,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,5,0} (by decide)

theorem mix_class (hc : ClassQ G) (hT : T.card = 3)
    (lin : ∀ e ∈ G, (e ∩ T).card ≤ 1)
    (gap : ∀ J ⊆ G, T ⊆ verts J → J.card + 3 ≤ (verts J).card)
    (hz : z ∈ T) (ht : t ∈ T) (ne : z ≠ t)
    (far : ∀ e ∈ G, z ∈ e → ∀ f ∈ G, t ∈ f → Disjoint e f ∧
      ∀ j ∈ G, ¬ Disjoint e j → ¬ Disjoint f j → ¬ Disjoint j T →
      ∀ k ∈ G, ¬ Disjoint e k → ¬ Disjoint f k → ¬ Disjoint k T → j = k) :
    ClassQ (insert T G) := by
  have hw := mix_class_weak hc hT lin hz ht ne far
  refine ⟨hw.1,Exterior.sparse_insert hc.2.1 ?_,hw.2⟩
  · open Exterior in
      obtain ⟨J,hj,eq⟩ := rank_attained G T
      rcases J.eq_empty_or_nonempty with rfl|jn
      · simp [Exterior.weight,support,hT] at eq
        omega
      have big : J.card + 3 ≤ (support J ∪ T).card := by
        by_cases sub : T ⊆ support J
        · rw [union_eq_left.mpr sub]
          exact gap J hj sub
        have less := card_lt_card (show support J ⊂ support J ∪ T from
          ⟨subset_union_left,fun h => sub (subset_union_right.trans h)⟩)
        have low := sparse_count (hc.1.mono hj) (sparse_subset hc.2.1 hj) jn
        change J.card + 2 ≤ (support J).card at low
        omega
      unfold Exterior.weight at eq
      omega

end JSP621.Score
