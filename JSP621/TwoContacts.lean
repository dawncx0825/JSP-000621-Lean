module

public import JSP621.Local
public import JSP621.BlockDrop

/-!
An ordinary two-contact reduction using only edge-minimality for the weak
target. It does not use the auxiliary induction hypothesis of Liu §5.
-/

@[expose] public section
namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H R : System α} {k : Fin 3}
  {g : ℕ → α} {f : Finset α} {x y : α}

def externalEdges (H : System α) (k : Fin 3) (g : ℕ → α) :=
  (H \ edges k g).filter fun e => ¬ Disjoint e (inside g)

/-- Erasing a single external edge allows all other edges meeting the
interior to be covered by three points. -/
theorem three_after_erase (hcard : (contacts H k g).card = 2)
    (hf : f ∈ externalEdges H k g) :
    ∃ T : Finset α, T.card ≤ 3 ∧
      IsTransversal ((H \ del H (inside g)).erase f) T := by
  obtain ⟨-,hn⟩ := mem_filter.mp hf
  obtain ⟨x,hx,hxi⟩ := not_disjoint_iff.mp hn
  have hp : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
    mem_sigma.mpr ⟨(mem_filter.mp hf).1,mem_inter.mpr ⟨hx,hxi⟩⟩
  have hs : contacts (H.erase f) k g ⊆ (contacts H k g).erase ⟨f,x⟩ := by
    intro p h
    obtain ⟨he,hv⟩ := mem_sigma.mp h
    obtain ⟨he,he'⟩ := mem_sdiff.mp he
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨fun hh => hne (congrArg Sigma.fst hh),
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hm,he'⟩,hv⟩⟩
  have hu := card_le_card hs
  rw [card_erase_of_mem hp,hcard] at hu
  obtain ⟨T,ht,-,hc⟩ := cover_exposed (exposed_of_scored hu)
  refine ⟨T,ht,?_⟩
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  obtain ⟨he,hnd⟩ := mem_sdiff.mp he
  exact hc _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,he⟩,
    fun hd => hnd (mem_filter.mpr ⟨he,(mem_filter.mp hd).2⟩)⟩)

/-- A minimal weak counterexample must pay at least four points upon
restoring a seven-point interior, irrespective of the number of contacts. -/
theorem weak_drop_lower (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H) :
    tau (del H (inside g)) + 4 ≤ tau H := by
  have hv : inside g ⊆ verts H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hmem : i ∈ (base k).biUnion id := by
      rw [(incidence k).2.1]
      exact mem_union_right _ hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn hg]
    decide
  have hs := del_ssubset hv (card_pos.mp (by omega))
  have h := mini _ hs
  have := card_verts_eq_del hv
  omega

/-- Restoring the part touching the interior, allowing a single extra edge. -/
theorem restore_two {U T : Finset α} (hu : IsTransversal (del H (inside g)) U)
    (ht : IsTransversal ((H \ del H (inside g)).erase f) T)
    (hh : (f ∩ U).Nonempty) : tau H ≤ U.card + T.card := by
  have h : IsTransversal H (U ∪ T) := by
    intro e he
    by_cases hD : e ∈ del H (inside g)
    · exact isTransversal_mono subset_union_left hu e hD
    by_cases heq : e = f
    · subst e
      obtain ⟨x,hx⟩ := hh
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩⟩
    exact isTransversal_mono subset_union_right ht e
      (mem_erase.mpr ⟨heq,mem_sdiff.mpr ⟨he,hD⟩⟩)
  exact (tau_le_card h).trans (card_union_le _ _)

theorem weak_two_drop (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    tau H = tau (del H (inside g)) + 4 := by
  obtain ⟨⟨e,x⟩,he⟩ := card_pos.mp (show 0 < (contacts H k g).card by omega)
  obtain ⟨he,hx⟩ := mem_sigma.mp he
  obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
  obtain ⟨T, ht, hT⟩ := three_after_erase (f := e) hcard
    (mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨x,hxe,hxi⟩⟩)
  obtain ⟨U,hu,-⟩ := exists_tauSet (ha.mono (del_subset H (inside g))).edges_nonempty
  have h := restore_two (isTransversal_mono (subset_insert x U) hu.1) hT
    ⟨x, mem_inter.mpr ⟨hxe, mem_insert_self _ _⟩⟩
  have := card_insert_le x U
  have := hu.2
  have := weak_drop_lower bad mini hg hb
  omega

theorem weak_two_unavailable (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) (hf : f ∈ externalEdges H k g)
    (hx : x ∈ f) : ¬ Available (del H (inside g)) x := by
  rintro ⟨U,hu,hxU⟩
  obtain ⟨T, ht, hT⟩ := three_after_erase hcard hf
  have h := restore_two hu.1 hT ⟨x,mem_inter.mpr ⟨hx,hxU⟩⟩
  have := hu.2
  have := weak_drop_lower bad mini hg hb
  omega

/-- Losing two more exterior vertices would otherwise allow a nine-point
deletion costing only four cover points. No availability assumption needed. -/
theorem weak_two_pair_drop (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2)
    (hx : x ∈ verts H \ inside g) (hy : y ∈ verts H \ inside g) (hne : x ≠ y) :
    tau (del (del H (inside g)) {x,y}) < tau (del H (inside g)) := by
  have hd := weak_two_drop ha bad mini hg hb hcard
  have hv : inside g ⊆ verts H := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hmem : i ∈ (base k).biUnion id := by
      rw [(incidence k).2.1]
      exact mem_union_right _ hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hmem
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn hg]
    decide
  have hsub : insert x (insert y (inside g)) ⊆ verts H :=
    insert_subset (mem_sdiff.mp hx).1 (insert_subset (mem_sdiff.mp hy).1 hv)
  have h9 : (insert x (insert y (inside g))).card = 9 := by
    rw [card_insert_of_notMem (by simp [hne,(mem_sdiff.mp hx).2]),
      card_insert_of_notMem (mem_sdiff.mp hy).2, h7]
  have h := mini _ (del_ssubset hsub (insert_nonempty _ _))
  have := card_verts_eq_del hsub
  have he : del (del H (inside g)) {x,y} = del H (insert x (insert y (inside g))) := by
    ext e
    simp [del, and_comm, and_left_comm, and_assoc]
  rw [he]
  omega

theorem weak_two_pair (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2)
    (hx : x ∈ verts H \ inside g) (hy : y ∈ verts H \ inside g) (hne : x ≠ y)
    (hu : ¬ Available (del H (inside g)) x) :
    tau (del (del H (inside g)) {x,y}) + 1 = tau (del H (inside g)) := by
  have hl := weak_two_pair_drop ha bad mini hg hb hcard hx hy hne
  have har := ha.mono (del_subset H (inside g))
  have ht := tau_del_of_forced har.edges_nonempty (y := x)
    (fun T hT hm => hu ⟨T,hT,hm⟩)
  have hup := tau_le_tau_del_add_one (har.mono (del_subset _ {x})).edges_nonempty y
  have he : del (del (del H (inside g)) {x}) {y} = del (del H (inside g)) {x,y} := by
    ext e
    simp [del, and_comm, and_left_comm, and_assoc]
  rw [he] at hup
  omega

end JSP621.Block

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H K : System α} {k : Fin 3}
  {g : ℕ → α} {x y : α}

/-- One of the ends enables both contacts at a total interior cost of
three. That end is necessarily unavailable in the exterior. -/
theorem weak_two_end (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    ∃ z ∈ ends.image g, ¬ Available (del H (inside g)) z := by
  obtain ⟨⟨e,x⟩,⟨f,y⟩,-,heq⟩ := card_eq_two.mp hcard
  have hx : x ∈ inside g := (mem_inter.mp (mem_sigma.mp
    (show (⟨e,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g by rw [heq]; simp)).2).2
  have hy : y ∈ inside g := (mem_inter.mp (mem_sigma.mp
    (show (⟨f,y⟩ : Σ _ : Finset α, α) ∈ contacts H k g by rw [heq]; simp)).2).2
  obtain ⟨z,hz,T,-,ht,hxt,hyt,hh⟩ := prescribe_two k g hx hy
  refine ⟨z,hz,?_⟩
  rintro ⟨U,hu,hzu⟩
  have htr : IsTransversal H (U ∪ T) := by
    intro a ha
    by_cases hD : a ∈ del H (inside g)
    · exact isTransversal_mono subset_union_left hu.1 a hD
    by_cases hB : a ∈ edges k g
    · exact isTransversal_mono (insert_subset (mem_union_left _ hzu) subset_union_right) hh a hB
    have hd : ¬ Disjoint a (inside g) := fun hd => hD (mem_filter.mpr ⟨ha,hd⟩)
    obtain ⟨v,hva,hv⟩ := not_disjoint_iff.mp hd
    have hp : (⟨a,v⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
      mem_sigma.mpr ⟨mem_sdiff.mpr ⟨ha,hB⟩,mem_inter.mpr ⟨hva,hv⟩⟩
    rw [heq,mem_insert,mem_singleton] at hp
    have hvt : v ∈ T := by
      rcases hp with hp|hp
      · have hvx : v = x := congrArg (fun p : Σ _ : Finset α, α => p.2) hp
        exact hvx.symm ▸ hxt
      · have hvy : v = y := congrArg (fun p : Σ _ : Finset α, α => p.2) hp
        exact hvy.symm ▸ hyt
    exact ⟨v,mem_inter.mpr ⟨hva,mem_union_right _ hvt⟩⟩
  have := (tau_le_card htr).trans (card_union_le _ _)
  have := hu.2
  have := weak_drop_lower bad mini hg hb
  omega

/-- Deleting an unavailable exterior x preserves the cover number, and
every other exterior point y then becomes available. -/
theorem weak_two_available_after (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2)
    (hx : x ∈ verts H \ inside g) (hy : y ∈ verts H \ inside g) (hne : x ≠ y)
    (hu : ¬ Available (del H (inside g)) x) :
    Available (del (del H (inside g)) {x}) y := by
  have hp := weak_two_pair ha bad mini hg hb hcard hx hy hne hu
  have har := ha.mono (del_subset H (inside g))
  have ht := tau_del_of_forced har.edges_nonempty (y := x)
    (fun T hT hm => hu ⟨T,hT,hm⟩)
  apply (available_iff (har.mono (del_subset _ {x}))).mpr
  have he : del (del (del H (inside g)) {x}) {y} = del (del H (inside g)) {x,y} := by
    ext e
    simp [del, and_comm, and_left_comm, and_assoc]
  rw [he,ht]
  exact hp.symm

/-- Any equal-cost subfamily of the exterior can omit at most one
exterior point, even when it omits additional redundant edges. -/
theorem weak_two_support (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2)
    (hk : K ⊆ del H (inside g)) (ht : tau K = tau (del H (inside g))) :
    ((verts H \ inside g) \ verts K).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  by_contra hne
  have h := weak_two_pair_drop ha bad mini hg hb hcard hx hy hne
  have hs : K ⊆ del (del H (inside g)) {x,y} := by
    intro e he
    refine mem_filter.mpr ⟨hk he,disjoint_left.mpr ?_⟩
    intro z hz hm
    rcases mem_insert.mp hm with rfl | hm
    · exact hx' (mem_verts_of_mem he hz)
    rw [mem_singleton.mp hm] at hz
    exact hy' (mem_verts_of_mem he hz)
  have := tau_mono ((ha.mono (del_subset _ _)).mono (del_subset _ _)).edges_nonempty hs
  omega

end JSP621.Block
