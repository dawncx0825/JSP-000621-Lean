module
public import JSP621.ScoreRestore

/-!
One intact block, Liu §3.1. The bound on the links and positions of a
critical reduction is obtained by counting the actual images of the six
base edges. No hypothesis on connectivity after deletion is required.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {k : Fin 3} {g : ℕ → α}

theorem label_mem {e : Finset ℕ} (he : e ∈ base k) {i : ℕ} (hi : i ∈ e) :
    i ∈ ends ∪ interior := by
  rw [← (incidence k).2.1]
  exact mem_biUnion.mpr ⟨e,he,hi⟩

theorem labels_inj (hg : Set.InjOn g ↑(ends ∪ interior)) (k : Fin 3) :
    Set.InjOn (Finset.image g) ↑(base k) := by
  have h : ∀ a ∈ base k, ∀ b ∈ base k, image g a = image g b → a ⊆ b := by
    intro a ha b hb heq i hi
    have hmem := mem_image_of_mem g hi
    rw [heq] at hmem
    obtain ⟨j,hj,hji⟩ := mem_image.mp hmem
    exact hg (label_mem hb hj) (label_mem ha hi) hji ▸ hj
  intro a ha b hb heq
  exact Subset.antisymm (h a ha b hb heq) (h b hb a ha heq.symm)

theorem interior_support (hb : edges k g ⊆ H) : inside g ⊆ verts H := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hmem : i ∈ (base k).biUnion id := by
    rw [(incidence k).2.1]
    exact mem_union_right _ hi
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
  exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)

theorem end_support (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) :
    ends.image g ⊆ verts H \ inside g := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hmem : i ∈ (base k).biUnion id := by
    rw [(incidence k).2.1]
    exact mem_union_left _ hi
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
  refine mem_sdiff.mpr ⟨mem_verts_of_mem (hb (mem_image_of_mem _ he))
    (mem_image_of_mem _ hie),?_⟩
  intro h
  obtain ⟨j,hj,hji⟩ := mem_image.mp h
  have hji' := hg (mem_union_right _ hj) (mem_union_left _ hi) hji
  exact disjoint_left.mp (by decide : Disjoint ends interior) hi (hji' ▸ hj)

set_option maxRecDepth 4096 in
theorem edge_table : ∀ k : Fin 3,
    (∀ e ∈ base k, (e ∩ interior).Nonempty) ∧
    (∑ e ∈ base k, (e \ interior).card) = 2 := by decide +kernel

theorem gone (hb : edges k g ⊆ H) (hk : K ⊆ del H (inside g)) :
    edges k g ⊆ H \ K := by
  intro e he
  refine mem_sdiff.mpr ⟨hb he,?_⟩
  intro hek
  obtain ⟨b,hb',rfl⟩ := mem_image.mp he
  obtain ⟨i,hi⟩ := (edge_table k).1 b hb'
  obtain ⟨hi,hii⟩ := mem_inter.mp hi
  exact disjoint_left.mp (mem_filter.mp (hk hek)).2
    (mem_image_of_mem _ hi) (mem_image_of_mem _ hii)

theorem base_positions (hg : Set.InjOn g ↑(ends ∪ interior))
    (hk : K ⊆ del H (inside g)) (k : Fin 3) :
    (positions (edges k g) (verts K)).card ≤ 2 := by
  have hd : Disjoint (verts K) (inside g) :=
    (disjoint_verts_del H (inside g)).mono_left (verts_mono hk)
  unfold positions edges
  rw [card_sigma,sum_image (labels_inj hg k),← (edge_table k).2]
  apply sum_le_sum
  intro e _
  refine le_trans (card_le_card ?_) (card_image_le (f := g) (s := e \ interior))
  intro x hx
  obtain ⟨hme,hx⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hme
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun h =>
    disjoint_left.mp hd hx (mem_image_of_mem _ h)⟩)

theorem block_budget (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hk : K ⊆ del H (inside g)) :
    (links H K).card + (incidences H K).card + 20 ≤ 4 * (H \ K).card := by
  let A := edges k g
  let J := (H \ K) \ A
  have hs : A ⊆ H \ K := gone hb hk
  have hsize : A.card = 6 := by
    unfold A edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have hj : J.card + A.card = (H \ K).card := card_sdiff_add_card_eq_card hs
  have hp : (positions A (verts K)).card ≤ 2 := base_positions hg hk k
  have he : (incidences H K).card =
      (positions J (verts K)).card + (positions A (verts K)).card := by
    unfold incidences positions J
    rw [card_sigma,card_sigma,card_sigma,sum_sdiff hs]
  have hpos : (positions J (verts K)).card ≤ J.card * 3 := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ verts K).card ≤ ∑ _e ∈ J, 3 := by
      apply sum_le_sum
      intro e hm
      exact (card_le_card inter_subset_left).trans (h3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1)
    simpa using h
  have hsub : links H K ⊆ J ∪ (positions A (verts K)).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    by_cases hm : e ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨hm,hx⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  have hl := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  omega

end JSP621.Score
