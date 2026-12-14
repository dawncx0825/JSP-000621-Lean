module
public import JSP621.GridData
public import JSP621.MarkPair

/-! Incidence budget for two disjoint requirements on five points.
A retained mark uses one of the two original incidences at each of its
non-leaf letters. The low letters cannot be interior to an old base. -/
@[expose] public section
namespace JSP621.Score.GridData
open E757 PA757 Finset Packing Five
variable {α : Type*} [DecidableEq α] {H N B C K : System α}
  {F P T V X : Finset α} {Q : Finset (Occ α)}
local notation "M" => insert P (insert T B)

def due (K : System α) (F P T : Finset α) (x : α) :=
  (if x ∈ P \ F then 1 + absent K P else 0) +
  (if x ∈ T \ F then 1 + absent K T else 0)

def bill (B K : System α) (F P T X : Finset α) :=
  ∑ x ∈ X, (due K F P T x + deg (B \ K) x)

variable (d : GridData H N B F P T V)
include d

theorem pair_out : P ∉ B := by
  intro h
  have := d.cl.1.1.card3 _ h
  have := d.two
  omega

theorem different : P ≠ T := by
  intro eq
  have := d.three
  have := d.two
  rw [eq] at this
  omega

theorem reserve {X : System α} (sub : X ⊆ B) (out : T ∉ X) :
    ∃ Y ⊆ T, Y.card = 2 ∧ ∀ e ∈ X, ¬ Y ⊆ e := by
  have n := card_sdiff_add_card_inter T F
  rw [d.three,d.right] at n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ F).card by omega)
  obtain ⟨xt,xf⟩ := mem_inter.mp hx
  obtain ⟨y,z,ne,eq⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    rw [card_erase_of_mem xt,d.three])
  have yt := mem_erase.mp (show y ∈ T.erase x by rw [eq];simp)
  have zt := mem_erase.mp (show z ∈ T.erase x by rw [eq];simp)
  by_cases h : ∀ e ∈ X, ¬ ({x,y} : Finset α) ⊆ e
  · exact ⟨_,insert_subset xt (singleton_subset_iff.mpr yt.2),card_pair yt.1.symm,h⟩
  push Not at h
  obtain ⟨e,he,s⟩ := h
  refine ⟨_,insert_subset xt (singleton_subset_iff.mpr zt.2),card_pair zt.1.symm,?_⟩
  intro f hf r
  have same := card_le_one.mp (d.low x xf) _ (mem_filter.mpr ⟨sub he,s (by simp)⟩)
    _ (mem_filter.mpr ⟨sub hf,r (by simp)⟩)
  subst f
  have te : T ⊆ e := by
    rw [← insert_erase xt,eq]
    exact insert_subset (s (by simp)) (insert_subset (s (by simp)) (singleton_subset_iff.mpr (r (by simp))))
  exact out ((eq_of_subset_of_card_le te (by rw [d.three,d.cl.1.1.card3 _ (sub he)])).symm ▸ he)

theorem nonempty : ∀ e ∈ M, e.Nonempty := by
  intro e he
  rcases mem_insert.mp he with rfl|h
  · exact card_pos.mp (by rw [d.two];decide)
  rcases mem_insert.mp h with rfl|h
  · exact card_pos.mp (by rw [d.three];decide)
  exact d.cl.1.edges_nonempty e h

theorem bill_total (K : System α) :
    ∑ C ∈ comps K, bill B K F P T (verts C) ≤
      3 + absent K P + 2 * absent K T + 3 * (B \ K).card := by
  let U := (comps K).biUnion verts
  have dis : (comps K : Set (System α)).PairwiseDisjoint verts :=
    fun _ h _ k => disjoint_verts_of_comps h k
  have p : (U.filter fun x => x ∈ P \ F).card ≤ 1 :=
    (card_le_card (show _ ⊆ P \ F from fun _ h => (mem_filter.mp h).2)).trans d.left.le
  have t : (U.filter fun x => x ∈ T \ F).card ≤ 2 :=
    (card_le_card (show _ ⊆ T \ F from fun _ h => (mem_filter.mp h).2)).trans d.right.le
  have cnt : (positions (B \ K) U).card ≤ 3 * (B \ K).card := by
    rw [positions,card_sigma]
    have le : ∑ e ∈ B \ K, (e ∩ U).card ≤ ∑ _e ∈ B \ K, 3 :=
      sum_le_sum fun _ he => (card_le_card inter_subset_left).trans
        (d.cl.1.1.card3 _ (mem_sdiff.mp he).1).le
    simpa [mul_comm] using le
  have dx : (∑ x ∈ U, due K F P T x) ≤ 3 + absent K P + 2 * absent K T := by
    unfold due
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ p) (Nat.mul_le_mul_right _ t)).trans (by omega)
  unfold bill
  rw [← sum_biUnion dis,sum_add_distrib,← incidence_degree]
  exact Nat.add_le_add dx cnt

theorem charge_point (hk : K ⊆ M) (hc : C ∈ comps K) {x : α} (xc : x ∈ verts C)
    (xf : x ∉ F) : deg N x ≤ deg C x + (due K F P T x + deg (B \ K) x) := by
  have add := split_degree d.bs.1 x
  have cs := isClosedIn_of_mem_comps hc
  have rest := d.restore x (verts_mono (cs.1.trans hk) xc) xf
  have base := split_degree (show C ∩ B ⊆ C from inter_subset_left) x
  have le : deg B x ≤ deg (C ∩ B) x + deg (B \ K) x := by
    have sub : B.filter (x ∈ ·) ⊆ (C ∩ B).filter (x ∈ ·) ∪ (B \ K).filter (x ∈ ·) := by
      intro e he
      obtain ⟨eb,xe⟩ := mem_filter.mp he
      by_cases ek : e ∈ K
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨cs.2 _ ek
          (not_disjoint_iff.mpr ⟨_,xe,xc⟩),eb⟩,xe⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨eb,ek⟩,xe⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have extra : ∀ e ∈ K, x ∈ e → e ∉ B → 1 ≤ deg (C \ (C ∩ B)) x := by
    intro e ek xe eb
    exact one_le_deg (mem_verts_of_mem (mem_sdiff.mpr ⟨cs.2 _ ek
      (not_disjoint_iff.mpr ⟨_,xe,xc⟩),fun h => eb (mem_inter.mp h).2⟩) xe)
  by_cases xp : x ∈ P
  · have xt := disjoint_left.mp d.sep xp
    by_cases pk : P ∈ K
    · have := extra P pk xp d.pair_out
      simp [due,absent,xp,xt,xf,pk] at rest ⊢
      omega
    simp [due,absent,xp,xt,xf,pk] at rest ⊢
    omega
  by_cases xt : x ∈ T
  · by_cases tk : T ∈ K
    · have := extra T tk xt d.triple_out
      simp [due,absent,xp,xt,xf,tk] at rest ⊢
      omega
    simp [due,absent,xp,xt,xf,tk] at rest ⊢
    omega
  simp [xp,xt] at rest
  omega

theorem transfer (hk : K ⊆ M) (hc : C ∈ comps K)
    (family : Family B C Q) : 3 * amount C Q ≤ 2 * bill B K F P T (verts C) := by
  have each : ∀ a ∈ Q, 3 * score C a.1 a.2 ≤ 2 * bill B K F P T a.2 := by
    intro a ha
    have hv := family.1 a ha
    have old : Valid B B a := ⟨hv.1,hv.1,hv.2.2⟩
    have le : (positions N a.2).card ≤ (positions C a.2).card + bill B K F P T a.2 := by
      rw [incidence_degree,incidence_degree,bill,← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      exact d.charge_point hk hc (hv.support hx) (fun xf => by
        have := d.low _ xf
        have := old.degree hx
        omega)
    have an := hv.1.trans d.bs.1
    have high := d.rob a ⟨an,an,hv.2.2⟩
    have := pos_cut an a.2
    have := pos_cut hv.2.1 a.2
    unfold score
    omega
  have all := sum_le_sum each
  unfold bill at all ⊢
  rw [← mul_sum,← mul_sum,← sum_biUnion family.2] at all
  have sub : Q.biUnion Prod.snd ⊆ verts C := by
    intro p hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
    exact (family.1 a ha).support pa
  exact all.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))

theorem triple_floor (hc : T ∈ C) :
    2 ≤ bill B K F P T (verts C) := by
  have sub : T \ F ⊆ verts C := fun _ h => mem_verts_of_mem hc (mem_sdiff.mp h).1
  have bound : ∑ _x ∈ T \ F, 1 ≤ bill B K F P T (verts C) := by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun x => due K F P T x + deg (B \ K) x) sub)
    apply sum_le_sum
    intro x hx
    unfold due
    rw [ite_eq_left hx]
    omega
  simpa [d.right] using bound

end JSP621.Score.GridData
