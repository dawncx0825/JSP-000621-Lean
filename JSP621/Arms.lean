module
public import JSP621.TwoContacts

/-!
Liu §5, the two contacts of a block, for an edge-minimal violation of
the weak inequality. No auxiliary induction on marked systems is used.
-/

@[expose] public section
namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
  {g : ℕ → α} {f l : Finset α} {i j : ℕ}

/-- Data in the original family, with interior labels retained. -/
structure TwoArms (H : System α) (k : Fin 3) (g : ℕ → α)
    (f l : Finset α) (i j : ℕ) : Prop where
  arms : externalEdges H k g = {f,l}
  distinct : f ≠ l
  pos : i ∈ interior
  pos' : j ∈ interior
  different : i ≠ j
  contact : f ∩ inside g = {g i}
  contact' : l ∩ inside g = {g j}
  blocked : ¬ possible k ∅ {i,j}

theorem TwoArms.first (a : TwoArms H k g f l i j) : g i ∈ f :=
  (mem_inter.mp (a.contact.symm ▸ mem_singleton_self (g i) :
    g i ∈ f ∩ inside g)).1

theorem TwoArms.flip (a : TwoArms H k g f l i j) : TwoArms H k g l f j i :=
  ⟨by rw [a.arms,pair_comm], a.distinct.symm,a.pos',a.pos,a.different.symm,
   a.contact',a.contact,by rw [pair_comm]; exact a.blocked⟩

theorem TwoArms.off_pair (a : TwoArms H k g f l i j) (ha : InA H) :
    (f \ inside g).card = 2 ∧
    f = insert (g i) (f \ inside g) ∧ f \ inside g ⊆ verts H \ inside g := by
  have hf : f ∈ externalEdges H k g := by rw [a.arms]; simp
  have he := (mem_sdiff.mp (mem_filter.mp hf).1).1
  have h3 := ha.1.card3 f he
  have hh := card_sdiff_add_card_inter f (inside g)
  rw [a.contact,card_singleton] at hh
  refine ⟨by omega,?_,?_⟩
  · ext x
    constructor
    · intro hx
      by_cases hm : x ∈ inside g
      · have hi : x ∈ f ∩ inside g := mem_inter.mpr ⟨hx,hm⟩
        rw [a.contact] at hi
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hi))
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hx,hm⟩)
    · intro hx
      rcases mem_insert.mp hx with rfl|hh'
      · exact a.first
      exact (mem_sdiff.mp hh').1
  · intro x hx
    exact mem_sdiff.mpr ⟨mem_verts_of_mem he (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

private theorem one_contact {x y : α}
    (he : contacts H k g = {⟨f,x⟩,⟨l,y⟩}) (hne : f ≠ l) :
    f ∩ inside g = {x} := by
  ext v
  constructor
  · intro hv
    have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
    have hp : (⟨f,v⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
      mem_sigma.mpr ⟨(mem_sigma.mp hf).1,hv⟩
    rw [he,mem_insert,mem_singleton] at hp
    rcases hp with ha|ha
    · exact mem_singleton.mpr (congrArg (fun p : Σ _ : Finset α, α => p.2) ha)
    exact (hne (congrArg Sigma.fst ha)).elim
  · intro hv
    rw [mem_singleton.mp hv]
    have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
    exact (mem_sigma.mp hf).2

theorem weak_arms (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑interior) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    ∃ f l i j, TwoArms H k g f l i j := by
  obtain ⟨⟨f,x⟩,⟨l,y⟩,_,he⟩ := card_eq_two.mp hcard
  have hf : (⟨f,x⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
  have hl : (⟨l,y⟩ : Σ _ : Finset α, α) ∈ contacts H k g := by rw [he]; simp
  obtain ⟨hfx,hxi⟩ := mem_inter.mp (mem_sigma.mp hf).2
  obtain ⟨hly,hyi⟩ := mem_inter.mp (mem_sigma.mp hl).2
  have hpair : externalEdges H k g = {f,l} := by
    ext e
    rw [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨hh,hd⟩ := mem_filter.mp hm
      obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
      have hp : (⟨e,v⟩ : Σ _ : Finset α, α) ∈ contacts H k g :=
        mem_sigma.mpr ⟨hh,mem_inter.mpr ⟨hv,hv'⟩⟩
      rw [he,mem_insert,mem_singleton] at hp
      exact hp.imp (congrArg Sigma.fst) (congrArg Sigma.fst)
    · rintro (rfl|rfl)
      · exact mem_filter.mpr ⟨(mem_sigma.mp hf).1,not_disjoint_iff.mpr ⟨x,hfx,hxi⟩⟩
      exact mem_filter.mpr ⟨(mem_sigma.mp hl).1,not_disjoint_iff.mpr ⟨y,hly,hyi⟩⟩
  have hne : f ≠ l ∧ x ≠ y := by
    by_contra hn
    apply weak_no_block ha bad mini hg hb
    refine ⟨x,hxi,?_⟩
    intro e he' hnb hnd
    have hee : e ∈ externalEdges H k g := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he',hnb⟩,hnd⟩
    rw [hpair,mem_insert,mem_singleton] at hee
    rcases hee with rfl|rfl
    · exact hfx
    by_cases heq : f = e
    · exact heq ▸ hfx
    have : x = y := by_contra fun hxy => hn ⟨heq,hxy⟩
    exact this.symm ▸ hly
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hyi
  refine ⟨f,l,i,j,hpair,hne.1,hi,hj,fun e => hne.2 (congrArg g e),
    one_contact he hne.1,one_contact (by rw [he,pair_comm]) hne.1.symm,?_⟩
  rintro ⟨S,hS,hs⟩
  obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (del_subset H (inside g))).edges_nonempty
  obtain ⟨_,hc,ht⟩ := mem_optima.mp hS
  have htr : IsTransversal H (U ∪ S.image g) := by
    intro e hm
    by_cases hd : Disjoint e (inside g)
    · exact isTransversal_mono subset_union_left hU.1 e (mem_filter.mpr ⟨hm,hd⟩)
    by_cases hh : e ∈ edges k g
    · exact hits_image ht g (by simp) subset_union_right e hh
    have hee : e ∈ externalEdges H k g := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hh⟩,hd⟩
    rw [hpair,mem_insert,mem_singleton] at hee
    rcases hee with rfl|rfl
    · exact ⟨g i,mem_inter.mpr ⟨hfx,mem_union_right _ (mem_image_of_mem _ (hs (by simp)))⟩⟩
    exact ⟨g j,mem_inter.mpr ⟨hly,mem_union_right _ (mem_image_of_mem _ (hs (by simp)))⟩⟩
  have hc' : S.card = 3 := hc.trans (by decide)
  have hle := (tau_le_card htr).trans (card_union_le _ _)
  have hi' : (S.image g).card ≤ S.card := card_image_le
  have := hU.2
  have := weak_drop_lower bad mini hg hb
  omega
end JSP621.Block

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
  {g : ℕ → α} {f l : Finset α} {i j : ℕ}

/-- The 17 ordered-by-size blocked pairs, retaining the *unique* enabling
end (the label one or two). See the precise table
below, with respectively 5, 6, 6 pairs in the three block types. -/
def blockedPairs (b : Fin 3) (h : ℕ) : Finset (Finset ℕ) :=
  if b = 0 then
    if h = 1 then {{5,8},{5,9},{6,7}} else {{6,8},{7,9}}
  else if b = 1 then
    if h = 1 then {{5,6},{5,9},{7,8}} else {{4,6},{4,8},{7,9}}
  else
    if h = 1 then {{4,6},{4,9},{5,7}} else {{3,5},{3,7},{6,9}}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
theorem blocked_table : ∀ b : Fin 3, ∀ X ∈ interior.powersetCard 2,
    (¬ possible b ∅ X ↔ X ∈ blockedPairs b 1 ∨ X ∈ blockedPairs b 2) ∧
    (∀ h ∈ ends, X ∈ blockedPairs b h →
      possible b {h} X ∧
      (∀ z ∈ ends, possible b {z} X → z = h) ∧
      (∃ e ∈ base b, X ⊆ e ∧ e ⊆ interior) ∧
      (∃ x ∈ X, degree b x = 2) ∧
      (∀ x ∈ X, degree b x ≤ 3 ∧
        (x ∈ universal b → ∀ e ∈ base b, x ∈ e → e ⊆ interior) ∧
        (x ∉ universal b → degree b x = 2 ∧
          ∀ z ∈ ends, z ≠ h → ∃ e ∈ base b, x ∈ e ∧ z ∈ e))) := by
  decide +kernel

theorem TwoArms.labels (a : TwoArms H k g f l i j) :
    ({i,j} : Finset ℕ) ∈ interior.powersetCard 2 :=
  mem_powersetCard.mpr ⟨insert_subset a.pos (singleton_subset_iff.mpr a.pos'),card_pair a.different⟩

theorem TwoArms.universal (a : TwoArms H k g f l i j) :
    (i ∈ Block.universal k ∨ j ∈ Block.universal k) ∧ ¬ possible k ends {i,j} := by
  obtain ⟨⟨x,hx⟩,_,hn⟩ := incompatible k _ a.labels a.blocked
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  rw [mem_insert,mem_singleton] at hx
  refine ⟨?_, hn⟩
  rcases hx with rfl|rfl
  · exact Or.inl hx'
  exact Or.inr hx'

theorem TwoArms.enabled (a : TwoArms H k g f l i j) :
    ∃ z ∈ ends, {i,j} ∈ blockedPairs k z ∧ possible k {z} {i,j} ∧
      (∀ w ∈ ends, possible k {w} {i,j} → w = z) ∧
      (∃ e ∈ base k, ({i,j} : Finset ℕ) ⊆ e ∧ e ⊆ interior) ∧
      (∃ x ∈ ({i,j} : Finset ℕ), degree k x = 2) ∧
      (∀ x ∈ ({i,j} : Finset ℕ), degree k x ≤ 3 ∧
        (x ∈ Block.universal k → ∀ e ∈ base k, x ∈ e → e ⊆ interior) ∧
        (x ∉ Block.universal k → degree k x = 2 ∧
          ∀ w ∈ ends, w ≠ z → ∃ e ∈ base k, x ∈ e ∧ w ∈ e)) := by
  obtain ⟨hh,ht⟩ := blocked_table k _ a.labels
  rcases hh.mp a.blocked with h|h
  · exact ⟨1,by decide,h,ht 1 (by decide) h⟩
  exact ⟨2,by decide,h,ht 2 (by decide) h⟩

theorem TwoArms.extend_cover (a : TwoArms H k g f l i j)
    {U : Finset α} {E S : Finset ℕ} (hu : IsTransversal (del H (inside g)) U)
    (hE : E.image g ⊆ U) (hh : hits k E S)
    (hf : i ∈ S ∨ (f ∩ U).Nonempty) (hl : j ∈ S ∨ (l ∩ U).Nonempty) :
    tau H ≤ U.card + S.card := by
  have hit : ∀ (e : Finset α) (v : ℕ), g v ∈ e → v ∈ S ∨ (e ∩ U).Nonempty →
      (e ∩ (U ∪ S.image g)).Nonempty := by
    intro e v hv h
    rcases h with hm | ⟨x,hx⟩
    · exact ⟨g v, mem_inter.mpr ⟨hv,mem_union_right _ (mem_image_of_mem _ hm)⟩⟩
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩⟩
  have htr : IsTransversal H (U ∪ S.image g) := by
    intro e hm
    by_cases hd : Disjoint e (inside g)
    · exact isTransversal_mono subset_union_left hu e (mem_filter.mpr ⟨hm,hd⟩)
    by_cases he : e ∈ edges k g
    · exact hits_image hh g (hE.trans subset_union_left) subset_union_right e he
    have hee : e ∈ externalEdges H k g := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,he⟩,hd⟩
    rw [a.arms,mem_insert,mem_singleton] at hee
    rcases hee with rfl|rfl
    · exact hit _ _ a.first hf
    exact hit _ _ a.flip.first hl
  exact ((tau_le_card htr).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)

theorem TwoArms.enabling_unavailable (a : TwoArms H k g f l i j)
    (drop : tau (del H (inside g)) + 4 ≤ tau H)
    {z : ℕ} (hz : possible k {z} {i,j}) :
    ¬ Available (del H (inside g)) (g z) := by
  rintro ⟨U,hU,hzU⟩
  obtain ⟨S,hS,hij⟩ := hz
  obtain ⟨_,hc,ht⟩ := mem_optima.mp hS
  have hle := a.extend_cover hU.1 (by simpa using hzU) ht
    (Or.inl (hij (by simp))) (Or.inl (hij (by simp)))
  have hs : S.card ≤ 3 := by rw [hc,cost]; split <;> decide
  have := hU.2
  omega

/-- If the first contact is universal, no exterior cover with at most one
extra point and containing both ends may hit the second arm. -/
theorem TwoArms.avoid_other_arm (a : TwoArms H k g f l i j)
    (drop : tau (del H (inside g)) + 4 ≤ tau H)
    (hi : i ∈ Block.universal k)
    {U : Finset α} (hu : IsTransversal (del H (inside g)) U)
    (hc : U.card ≤ tau (del H (inside g)) + 1)
    (he : ends.image g ⊆ U) : Disjoint l U := by
  have hm := prescriptions k ends (mem_powerset.mpr (Subset.refl _))
  rw [ite_eq_left rfl] at hm
  obtain ⟨S,hS,hs⟩ := mem_biUnion.mp (hm.symm ▸ hi : i ∈ (optima k ends).biUnion id)
  obtain ⟨_,hcard,ht⟩ := mem_optima.mp hS
  have h2 : S.card = 2 := hcard.trans (by decide)
  by_contra hn
  have hpos := card_pos.mp (show 0 < (l ∩ U).card by
    by_contra! hem
    exact hn (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))))
  have := a.extend_cover hu he ht (Or.inl hs) (Or.inr hpos)
  omega
end JSP621.Block

namespace JSP621.Block
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3}
  {g : ℕ → α} {f l : Finset α} {i j : ℕ}

def whole (g : ℕ → α) := inside g ∪ ends.image g

theorem whole_facts (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H) :
    whole g ⊆ verts H ∧ (whole g).card = 9 ∧ ends.image g ⊆ verts H \ inside g ∧
    (ends.image g).card = 2 := by
  have hsub : whole g ⊆ verts H := by
    intro x hx
    unfold whole inside at hx
    rw [union_comm, ← image_union] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← (incidence k).2.1] at hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hi
    exact mem_verts_of_mem (hb (mem_image_of_mem _ he)) (mem_image_of_mem _ hie)
  refine ⟨hsub,?_,?_,?_⟩
  · unfold whole inside
    rw [union_comm, ← image_union, card_image_of_injOn hg]
    decide
  · intro x hx
    refine mem_sdiff.mpr ⟨hsub (mem_union_right _ hx),?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    intro hx
    obtain ⟨j,hj,heq⟩ := mem_image.mp hx
    have he : j = i := hg (mem_union_right _ hj) (mem_union_left _ hi) heq
    exact disjoint_left.mp (by decide : Disjoint ends interior) hi (he ▸ hj)
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_left))]
  decide

theorem del_whole (H : System α) (g : ℕ → α) :
    del H (whole g) = del (del H (inside g)) (ends.image g) := by
  ext e
  simp only [del,whole,mem_filter,disjoint_union_right,and_assoc]

/-- The seven interior vertices plus the two ends have *exact* price five.
The original argument only needs a price of four on the seven interiors. -/
theorem weak_whole_drop (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    tau H = tau (del H (whole g)) + 5 := by
  have hgi := hg.mono (coe_subset.mpr (subset_union_right (s₁ := ends) (s₂ := interior)))
  have hd := weak_two_drop ha bad mini hgi hb hcard
  obtain ⟨_,_,hsub,hsize⟩ := whole_facts hg hb
  obtain ⟨x,hx,hu⟩ := weak_two_end bad mini hgi hb hcard
  obtain ⟨y,z,hne,hpair⟩ := card_eq_two.mp hsize
  have hh : ∃ w, x ≠ w ∧ ends.image g = {x,w} := by
    rw [hpair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨z,hne,hpair⟩
    exact ⟨y,hne.symm,hpair.trans (pair_comm _ _)⟩
  obtain ⟨w,hxw,heq⟩ := hh
  have hw : w ∈ ends.image g := by rw [heq]; simp
  have hp := weak_two_pair ha bad mini hgi hb hcard (hsub hx) (hsub hw) hxw hu
  rw [del_whole,heq]
  omega

/-- A universal contact on the first arm implies the other arm misses
both ends and all points on that arm remain unavailable even after
also deleting the ends. In particular its off-pair is exterior to all nine. -/
theorem TwoArms.far (a : TwoArms H k g f l i j)
    (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) (hi : i ∈ Block.universal k) :
    Disjoint l (ends.image g) ∧ l \ inside g ⊆ verts H \ whole g ∧
    ∀ x ∈ l, ¬ Available (del H (whole g)) x := by
  have hgi := hg.mono (coe_subset.mpr (subset_union_right (s₁ := ends) (s₂ := interior)))
  have hd := weak_two_drop ha bad mini hgi hb hcard
  have hw := weak_whole_drop ha bad mini hg hb hcard
  have h2 := (whole_facts hg hb).2.2.2
  have avoid : ∀ U, IsTauSet (del H (whole g)) U → Disjoint l (ends.image g ∪ U) := by
    intro U hU
    have hs := hU.2
    have ht := hU.1
    rw [del_whole] at ht
    exact a.avoid_other_arm hd.ge hi (transversal_del_extend ht)
      ((card_union_le _ _).trans (by omega)) subset_union_left
  obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (del_subset H (whole g))).edges_nonempty
  have hl : Disjoint l (ends.image g) := (avoid U hU).mono_right subset_union_left
  refine ⟨hl,?_,?_⟩
  · intro x hx
    obtain ⟨hv,hni⟩ := mem_sdiff.mp ((a.flip.off_pair ha).2.2 hx)
    exact mem_sdiff.mpr ⟨hv,fun hm => (mem_union.mp hm).elim hni
      (disjoint_left.mp hl (mem_sdiff.mp hx).1)⟩
  · rintro x hx ⟨T,hT,hxT⟩
    exact disjoint_left.mp (avoid T hT) hx (mem_union_right _ hxT)

theorem weak_oriented_arms (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (hcard : (contacts H k g).card = 2) :
    ∃ f l i j, TwoArms H k g f l i j ∧ i ∈ universal k ∧
      (l \ inside g).card = 2 ∧ Disjoint l (ends.image g) ∧
      l \ inside g ⊆ verts H \ whole g ∧ ∀ x ∈ l, ¬ Available (del H (whole g)) x := by
  have hgi := hg.mono (coe_subset.mpr (subset_union_right (s₁ := ends) (s₂ := interior)))
  obtain ⟨f,l,i,j,a⟩ := weak_arms ha bad mini hgi hb hcard
  rcases a.universal.1 with hi|hj
  · exact ⟨f,l,i,j,a,hi,(a.flip.off_pair ha).1,a.far ha bad mini hg hb hcard hi⟩
  exact ⟨l,f,j,i,a.flip,hj,(a.off_pair ha).1,a.flip.far ha bad mini hg hb hcard hj⟩
end JSP621.Block
