module
public import JSP621.SharedBudget
public import JSP621.FivePairRigid

/-! Charge a shared-arm replacement against deletion at the even port. An intact nontransferring block contains a leaf end. Nonnegative excess therefore rules it out directly. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot pair pairR low_row pair_to_del fee fee_sum fee_mono at_most_one)
section
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α} {w u v : α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "V" => insert (g 0) (insert (g 1) (Singleton.singleton (g 2) : Finset α))
local notation "L" => insert (g 6) (insert (g 4) (Singleton.singleton (g 5) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))

private theorem add (G : System α) {x y z : α} (cl : ClassQ G)
    (fresh : x ∉ verts G) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (avoid : ∀ e ∈ G, y ∈ e → z ∉ e) : ClassQ (insert {x,y,z} G) := by
  apply cl.add_leaf fresh (mem_insert_self _ _) (by simp [xy,xz,yz])
  intro e he
  have no : x ∉ e := fun h => fresh (mem_verts_of_mem he h)
  have a := avoid _ he
  apply card_le_one.mpr
  intro u hu v hv
  simp only [mem_inter,mem_insert,mem_singleton] at hu hv
  grind

variable (a : SharedFrame N A g)
include a
theorem pair_class (del0 : ClassQ (del N {g 0})) (hw : w ∉ verts A)
    (apart : ∀ e ∈ N \ A, g 1 ∈ e → g 2 ∉ e) : ClassQ (pair N A g w) := by
  have n01 : g 0 ≠ g 1 := pair_ne a (by decide) (by decide) (by decide)
  have n02 : g 0 ≠ g 2 := pair_ne a (by decide) (by decide) (by decide)
  have n03 : g 0 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n04 : g 0 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n05 : g 0 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n06 : g 0 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n12 : g 1 ≠ g 2 := pair_ne a (by decide) (by decide) (by decide)
  have n13 : g 1 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n14 : g 1 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n15 : g 1 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n16 : g 1 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n23 : g 2 ≠ g 3 := pair_ne a (by decide) (by decide) (by decide)
  have n34 : g 3 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
  have n35 : g 3 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
  have n36 : g 3 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
  have n0w : g 0 ≠ w := fun h => hw (h ▸ a.label.vertex (by decide))
  have n3w : g 3 ≠ w := fun h => hw (h ▸ a.label.vertex (by decide))
  have l : L ∈ A := by
    simpa only [image_insert,image_singleton] using a.label.edge (show {6,4,5} ∈ five by decide)
  have c : ClassQ (insert L D) := by
    apply del0.sub
    apply insert_subset (mem_del_of_not_mem (a.sub l) (by simp [n04,n05,n06]))
    intro e he
    obtain ⟨he,off⟩ := mem_filter.mp he
    exact mem_del_of_not_mem (mem_sdiff.mp he).1 fun hx => disjoint_left.mp off hx (by simp)
  have zero : g 0 ∉ verts D := fun h => disjoint_left.mp
    (disjoint_verts_del _ _) h (mem_insert_self _ _)
  have three : g 3 ∉ verts D := fun h => disjoint_left.mp
    (disjoint_verts_del _ _) h (by simp)
  have z : g 0 ∉ verts (insert L D) := by rw [verts_insert]; simp [n04,n05,n06,zero]
  have c' := add _ c z n01 n02 n12 (by
    intro e he h1
    rcases mem_insert.mp he with rfl|he
    · simp [n14,n15,n16] at h1
    exact apart _ (mem_filter.mp he).1 h1)
  have q : g 3 ∉ verts (insert V (insert L D)) := by
    rw [verts_insert,verts_insert]
    simp [n03.symm,n13.symm,n23.symm,n34,n35,n36,three]
  rw [pair,insert_comm L Q,insert_comm V Q]
  apply add _ c' q n03.symm n3w n0w
  intro e he h0 hw'
  rcases mem_insert.mp he with rfl|he
  · simp only [mem_insert,mem_singleton] at hw'
    rcases hw' with rfl|rfl|rfl <;> exact hw (a.label.vertex (by decide))
  exact z (mem_verts_of_mem he h0)
end

section
variable {α : Type*} [DecidableEq α] {N A K : System α} {g : ℕ → α} {w u v : α} {b : Occ α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "V" => insert (g 0) (insert (g 1) (Singleton.singleton (g 2) : Finset α))
local notation "L" => insert (g 6) (insert (g 4) (Singleton.singleton (g 5) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
variable (a : SharedFrame N A g) (hw : w ∉ verts A)
include a hw
private theorem both (vb : Valid M M b) (touch : ¬ b.1 ⊆ D) :
    V ∈ b.1 ∧ Q ∈ b.1 ∧ L ∉ b.1 := by
  obtain ⟨low,low',six,three,only,_⟩ := pair_load a hw
  have off : L ∉ b.1 := by
    intro h
    have := (low_row vb h (fun _ hi => (E757.deg_mono vb.1 _).trans (low' _ hi))
      _ (mem_insert_self _ _)).2.trans ((E757.deg_mono vb.1 _).trans six)
    omega
  have hit : V ∈ b.1 ∨ Q ∈ b.1 := by
    obtain ⟨e,he,no⟩ := not_subset.mp touch
    have m := vb.1 he
    simp only [pair,mem_insert] at m
    rcases m with rfl|rfl|rfl|ed
    · exact Or.inl he
    · exact (off he).elim
    · exact Or.inr he
    exact (no ed).elim
  have high : 2 ≤ deg b.1 (g 0) := by
    rcases hit with bv|bq
    · exact (low_row vb bv (fun _ hi => (E757.deg_mono vb.1 _).trans (low _ hi))
        _ (mem_insert_self _ _)).2
    have va : Valid M b.1 b := ⟨vb.1,Subset.refl _,vb.2.2⟩
    have nq : g 3 ∉ b.2 := fun h => by have := (vb.degree h).trans three;omega
    have ne : g 3 ≠ g 0 := pair_ne a (by decide) (by decide) (by decide)
    apply va.degree
    by_contra nz
    have sub : Q ∩ b.2 ⊆ {w} := by
      intro x hx
      simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
      grind only
    have := (vb.two_inside bq).trans ((card_le_card sub).trans (card_singleton _).le)
    omega
  have sub : b.1.filter (g 0 ∈ ·) ⊆ {V,Q} := by
    intro e he
    simpa using only _ (vb.1 (mem_filter.mp he).1) (mem_filter.mp he).2
  have eq := eq_of_subset_of_card_le sub ((card_insert_le _ _).trans
    (by simpa [deg] using high))
  exact ⟨(mem_filter.mp (show V ∈ b.1.filter (g 0 ∈ ·) by rw [eq];simp)).1,
    (mem_filter.mp (show Q ∈ b.1.filter (g 0 ∈ ·) by rw [eq];simp)).1,off⟩

theorem pair_touch (vb : Valid M M b) (touch : ¬ b.1 ⊆ D) : g 0 ∈ b.2 :=
  (low_row vb (both a hw vb touch).1
    (fun _ hi => (E757.deg_mono vb.1 _).trans ((pair_load a hw).1 _ hi)) _ (mem_insert_self _ _)).1
end

section
variable {α : Type*} [DecidableEq α] {H N A K C B : System α} {g : ℕ → α} {w u v : α}
  {b : Occ α} {I : Finset α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)
theorem fee_transfer (hl : {g 3,w,v} ∈ N \ A) (a : SharedFrame N A g)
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

variable (a : SharedFrame N A g)
include a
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

theorem pair_special (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (hk : K ⊆ M) (ck : Critical K)
    (kc : C ∈ comps K) (arm : (verts C ∩ (top g ∪ bot g)).Nonempty) :
    6 * value unitCost C ≤ 2 * (fee R K v (verts C) : ℤ) + 6 := by
  have cs := (isClosedIn_of_mem_comps kc).1.trans hk
  have kn := (cl.1.mono hk).edges_nonempty
  have sm : size M < size H := by have := pair_size a hw hu hf hl; omega
  have cc := ck.component kn kc
  have co := component_connected kn kc
  have ih := first.smaller _ cl sm
  have core := ih C cs cc co
  obtain ⟨P,hp⟩ := exists_maximizing M C
  have bound := (core P hp).1.resolve_right fun h => pair_leaf a hw cl cs arm h.2.2
  let E := excess (value unitCost C) (amount C P)
  let c : ℕ := if E = 2 then 0 else if E = 1 then 3 else 6
  have pay : ∀ b ∈ P, 3 * score C b.1 b.2 ≤
      2 * fee R K v b.2 + (if g 0 ∈ b.2 then c else 0) := by
    intro b hb
    have hv := hp.1.1 b hb
    have vb := hv.mono cs
    have ps := hp.2.1 b hb
    by_cases old : b.1 ⊆ D
    · have bj := old.trans pair_to_del
      have lo := rob b ⟨bj,bj,hv.2.2⟩
      have pos := fee_transfer hl a hw kc (old_clear a vb old) hv.support hv.2.1 old
      unfold score at ps ⊢
      omega
    rw [ite_eq_left (pair_touch a hw vb old)]
    have cap : score C b.1 b.2 ≤ 2 := Nat.sub_le _ _
    have no : 0 ≤ E → score C b.1 b.2 ≠ 2 := by
      intro high full
      have leaf := (E757.deg_mono cs _).trans (pair_load a hw).2.2.2.1
      have hv3 := mem_verts_of_mem (both a hw vb old).2.1 (mem_insert_self _ _)
      have out := mem_sdiff.mpr ⟨hv3,show g 3 ∉ b.2 from fun m => by have := hv.degree m;omega⟩
      have := intact_end_degree unitCost (fun _ _ => le_rfl) co (cl.1.mono cs).edges_nonempty cc
        (fun _ he => (cl.1.1.card3 _ (cs he)).le) (fun _ s => ih _ (s.1.trans cs))
        ((nonnegative_iff hp).mpr high) hv full out
      omega
    by_cases tie : E = 2
    · exact (no (by omega) ((core P hp).2 tie b hb)).elim
    unfold c
    rw [ite_eq_right tie]
    split
    · have := no (by omega)
      omega
    omega
  have agg := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    fee_sum _ _ _ hp.1.2] at agg
  let F := P.filter fun b => g 0 ∈ b.2
  change 3 * amount C P ≤ 2 * fee R K v (P.biUnion Prod.snd) + F.card * c at agg
  have card : F.card ≤ 1 := at_most_one hp.1.2 _
  have cap : F.card * c ≤ c := (Nat.mul_le_mul_right _ card).trans (one_mul c).le
  have sub : P.biUnion Prod.snd ⊆ verts C := by
    intro z hz
    obtain ⟨b,hb,zb⟩ := mem_biUnion.mp hz
    exact (hp.1.1 b hb).support zb
  have mono : fee R K v (P.biUnion Prod.snd) ≤ fee R K v (verts C) := fee_mono v sub
  have combined : 3 * amount C P ≤ 2 * fee R K v (verts C) + c :=
    agg.trans (Nat.add_le_add (Nat.mul_le_mul_left _ mono) cap)
  unfold c E excess at combined
  unfold excess at bound
  split at combined
  · omega
  split at combined <;> omega
end

end JSP621.Score.SharedFrame
