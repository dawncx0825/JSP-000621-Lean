module

public import JSP621.TwoContacts

/-! A direct obstruction to a cheap replacement of two-contact blocks.
Minimality is over the full class Q, not the class of AP presentations. -/
@[expose] public section
namespace JSP621
open Finset E757 PA757 Erdos757EightFifteenths

variable {α : Type*} [DecidableEq α] {H : System α}

def ClassQ (H : System α) : Prop := InA H ∧ Sparse H ∧ QFree H

theorem ClassQ.sub {K : System α} (h : ClassQ H) (hs : K ⊆ H) : ClassQ K :=
  ⟨h.1.mono hs,sparse_subset h.2.1 hs,h.2.2.mono hs⟩

def size (H : System α) := (verts H).card + H.card

def LeastQ (H : System α) : Prop :=
  ClassQ H ∧ 4 * (verts H).card < 9 * tau H ∧
  ∀ K : System α, ClassQ K → size K < size H → 9 * tau K ≤ 4 * (verts K).card

theorem leastQ_of_failure (h : ¬ Erdos757.Target) : ∃ H : System ℝ, LeastQ H := by
  classical
  have ex : ∃ n : ℕ, ∃ H : System ℝ, size H = n ∧ ClassQ H ∧ 4 * (verts H).card < 9 * tau H := by
    obtain ⟨F,hF,hb,_,_,hv,_⟩ := counterexample_of_not_target h
    exact ⟨_,apEdges F,rfl,⟨apEdges_inA hF,apEdges_sparse hF,apEdges_QFree hF⟩,
      by rw [hv]; exact hb⟩
  obtain ⟨H,eq,hq,hb⟩ := Nat.find_spec ex
  refine ⟨H,hq,hb,?_⟩
  intro K hk lt
  by_contra! neg
  exact Nat.find_min ex (eq ▸ lt) ⟨K,rfl,hk,neg⟩

theorem LeastQ.mini (h : LeastQ H) : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card := by
  intro K hk
  exact h.2.2 K (h.1.sub hk.1)
    (Nat.add_lt_add_of_le_of_lt (card_le_card (verts_mono hk.1)) (card_lt_card hk))

/-- If seven vertices disappear at cost four, any triple among the
unavailable exterior points is forbidden as an ordinary insertion. -/
theorem LeastQ.no_insertion (h : LeastQ H) {I T : Finset α}
    (hi : I ⊆ verts H) (hi7 : I.card = 7)
    (drop : tau H ≤ tau (del H I) + 4)
    (ext : T ⊆ verts H \ I)
    (un : ∀ x ∈ T, ¬ Available (del H I) x) :
    ¬ ClassQ (insert T (del H I)) := by
  intro ok
  have sub := del_subset H I
  have hv : verts (insert T (del H I)) ⊆ verts H \ I := by
    rw [verts_insert]
    exact union_subset ext (fun x hx => mem_sdiff.mpr
      ⟨verts_mono sub hx,disjoint_left.mp (disjoint_verts_del H I) hx⟩)
  have vn := card_le_card hv
  rw [card_sdiff_of_subset hi] at vn
  have hn := card_le_card hi
  have hm := (card_insert_le T (del H I)).trans (Nat.add_le_add_right (card_le_card sub) 1)
  have le := h.2.2 _ ok (by unfold size; omega)
  obtain ⟨S,hs,_⟩ := exists_tauSet ok.1.edges_nonempty
  have htr : IsTransversal (del H I) S := fun e he => hs.1 e (mem_insert_of_mem he)
  have ht := tau_le_card htr
  have he := hs.2
  have hb := h.2.1
  obtain ⟨x,hx⟩ := hs.1 T (mem_insert_self _ _)
  exact un x (mem_inter.mp hx).1 ⟨S,⟨htr,by omega⟩,(mem_inter.mp hx).2⟩

theorem LeastQ.two_contacts (h : LeastQ H) {k : Fin 3} {g : ℕ → α}
    (hg : Set.InjOn g ↑Block.interior) (hb : Block.edges k g ⊆ H)
    (hc : (Block.contacts H k g).card = 2) {T : Finset α}
    (ht : T ⊆ verts H \ Block.inside g)
    (hut : ∀ x ∈ T, ∃ f ∈ Block.externalEdges H k g, x ∈ f) :
    ¬ ClassQ (insert T (del H (Block.inside g))) := by
  have hi : Block.inside g ⊆ verts H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hmem : i ∈ (Block.base k).biUnion id := by
      rw [(Block.incidence k).2.1]
      exact mem_union_right _ hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)
  have h7 : (Block.inside g).card = 7 := by
    unfold Block.inside
    rw [card_image_of_injOn hg]
    decide
  apply h.no_insertion hi h7 (Block.weak_two_drop h.1.1 h.2.1 h.mini hg hb hc).le ht
  intro x hx
  obtain ⟨f,hf,hx⟩ := hut x hx
  exact Block.weak_two_unavailable h.2.1 h.mini hg hb hc hf hx
end JSP621

namespace JSP621.Block
open Finset E757 PA757
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
    {g : ℕ → α} {x y : α}

/-- Any second unavailable exterior point misses an edge at an unavailable point.
The quantifier includes other unavailable points. -/
theorem weak_two_separate (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2)
    (hx : x ∈ verts H \ inside g) (hy : y ∈ verts H \ inside g) (hne : x ≠ y)
    (hu : ¬ Available (del H (inside g)) x)
    (hu' : ¬ Available (del H (inside g)) y) :
    ∃ e ∈ del H (inside g), x ∈ e ∧ y ∉ e := by
  obtain ⟨U, hU, hyU⟩ := weak_two_available_after ha bad mini hg hb hcard hx hy hne hu
  have har := ha.mono (del_subset H (inside g))
  have ht := tau_del_of_forced har.edges_nonempty (y := x)
    (fun T hT hm => hu ⟨T,hT,hm⟩)
  by_contra! cover
  apply hu'
  refine ⟨U,⟨?_,hU.2.trans ht⟩,hyU⟩
  intro e he
  by_cases hh : x ∈ e
  · exact ⟨y,mem_inter.mpr ⟨cover e he hh,hyU⟩⟩
  exact hU.1 e (mem_filter.mpr ⟨he, by simpa using hh⟩)

end JSP621.Block
