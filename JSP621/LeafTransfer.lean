module
public import JSP621.LeafReplacement
public import JSP621.LowContact

/-!
Transfer in the leaf substitution. The new edge cannot be a base edge,
and no new point can be an interior vertex. Only the two end incidences
and at most three positions per discarded old edge can lower the score.
-/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H G K O : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {x y t : α} {i j : ℕ} {a : Occ α}

theorem Data.small (d : Data G f l x y t) {z : α} (hz : z ∈ ({t,x,y} : Finset α)) :
    deg (insert f (insert l G)) z ≤ 1 := by
  have hz' : z ∉ verts G := fun h => disjoint_left.mp d.fresh h hz
  have hh : ∀ e ∈ (insert f (insert l G)).filter (z ∈ ·),
      (e = f ∧ z = x) ∨ (e = l ∧ z = y) := by
    intro e he
    obtain ⟨he,hze⟩ := mem_filter.mp he
    rw [mem_insert,mem_insert] at he
    rcases he with he|he|he
    · left
      rw [he] at hze
      exact ⟨he,mem_singleton.mp (d.first ▸ mem_inter.mpr ⟨hze,hz⟩)⟩
    · right
      rw [he] at hze
      exact ⟨he,mem_singleton.mp (d.second ▸ mem_inter.mpr ⟨hze,hz⟩)⟩
    exact (hz' (mem_verts_of_mem he hze)).elim
  apply card_le_one.mpr
  intro e he b hb
  have := hh _ he
  have := hh _ hb
  have := d.xy
  grind

theorem Data.t_leaf (d : Data G f l x y t) :
    deg (swap G f l x y t) t ≤ 1 := by
  have h : (swap G f l x y t).filter (t ∈ ·) ⊆ {{t,x,y}} := by
    intro e he
    obtain ⟨hm,ht⟩ := mem_filter.mp he
    simp only [swap,mem_insert] at hm
    rcases hm with hm|hm|hm|hm
    · exact mem_singleton.mpr hm
    · rw [hm] at ht
      exact (d.tx (mem_singleton.mp (d.first ▸ mem_inter.mpr ⟨ht,by simp⟩))).elim
    · rw [hm] at ht
      exact (d.ty (mem_singleton.mp (d.second ▸ mem_inter.mpr ⟨ht,by simp⟩))).elim
    exact (disjoint_left.mp d.fresh (mem_verts_of_mem hm ht) (by simp)).elim
  exact (card_le_card h).trans (card_singleton _).le

theorem Data.low (d : Data G f l x y t) {z : α} (hz : z ∈ ({t,x,y} : Finset α)) :
    deg (swap G f l x y t) z ≤ 2 := by
  have h := d.small hz
  unfold deg swap at *
  rw [filter_insert,ite_eq_left hz]
  exact (card_insert_le _ _).trans (by omega)

set_option maxRecDepth 4096 in
private theorem leaf_table : ∀ b : Fin 3, ∀ e ∈ base b, ∀ v ∈ e,
    2 ≤ degree b v ∨ ∃ u ∈ e, 3 ≤ degree b u := by decide +kernel

private theorem degree_bound (hg : Set.InjOn g ↑(ends ∪ interior))
    (hs : edges k g ⊆ H) (v : ℕ) : degree k v ≤ deg H (g v) := by
  have hi := (labels_inj hg k).mono
    (coe_subset.mpr (filter_subset (fun e => v ∈ e) (base k)))
  unfold degree
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro e he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  obtain ⟨hb,hv⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hs (mem_image_of_mem _ hb),mem_image_of_mem _ hv⟩

theorem Data.no_base (d : Data G f l x y t)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hs : edges k g ⊆ swap G f l x y t) :
    {t,x,y} ∉ edges k g := by
  intro h
  obtain ⟨e,he,heq⟩ := mem_image.mp h
  obtain ⟨v,hv,hvt⟩ := mem_image.mp (show t ∈ e.image g by rw [heq]; simp)
  rcases leaf_table k e he v hv with hi|⟨u,hu,hi⟩
  · have hh := hi.trans (degree_bound hg hs v)
    rw [hvt] at hh
    exact (by have := d.t_leaf; omega)
  have hh := hi.trans (degree_bound hg hs u)
  have := d.low (z := g u) (by rw [← heq]; exact mem_image_of_mem _ hu)
  omega

theorem Data.restrict (d : Data G f l x y t) (hk : K ⊆ swap G f l x y t)
    (hv : Valid O K a) :
    a.1 ⊆ insert f (insert l G) ∧ Disjoint a.2 {t,x,y} := by
  have hm := hv.mono hk
  have ha : a.1 ⊆ insert f (insert l G) := by
    obtain ⟨-,hs,k,g,hg,he,-⟩ := hm
    rw [he] at hs ⊢
    intro e he
    rcases mem_insert.mp (hs he) with heq|h
    · exact (d.no_base hg hs (heq ▸ he)).elim
    exact h
  have valid : Valid O (insert f (insert l G)) a := ⟨hv.1,ha,hv.2.2⟩
  refine ⟨ha,disjoint_left.mpr ?_⟩
  intro z hz hm
  have := valid.degree hz
  have := d.small hm
  omega

theorem transfer_occ (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hk : K ⊆ swap (del H (inside g)) f l (g i) (g j) t)
    (hv : Valid O K a) :
    Valid H H a ∧ a.2 ⊆ verts H \ inside g := by
  obtain ⟨ha,hd⟩ := d.restrict hk hv
  have hs := ha
  rw [delete_base ar hb] at hs
  have hm : a.1 ⊆ H := hs.trans sdiff_subset
  have valid : Valid H H a := ⟨hm,hm,hv.2.2⟩
  refine ⟨valid,?_⟩
  have hh : Valid O (insert f (insert l (del H (inside g)))) a := ⟨hv.1,ha,hv.2.2⟩
  intro z hz
  refine mem_sdiff.mpr ⟨valid.support hz,?_⟩
  intro hi
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp (hh.support hz)
  apply disjoint_left.mp hd hz
  rw [mem_insert,mem_insert] at he
  rcases he with he|he|he
  · rw [he] at hze
    have h : z ∈ f ∩ inside g := mem_inter.mpr ⟨hze,hi⟩
    rw [ar.contact,mem_singleton] at h
    simp [h]
  · rw [he] at hze
    have h : z ∈ l ∩ inside g := mem_inter.mpr ⟨hze,hi⟩
    rw [ar.contact',mem_singleton] at h
    simp [h]
  exact (disjoint_left.mp (mem_filter.mp he).2 hze hi).elim

private theorem exterior_bound (hg : Set.InjOn g ↑(ends ∪ interior))
    (h3 : ∀ e ∈ H, e.card ≤ 3) (K : System α) (k : Fin 3) :
    (positions ((H ∪ K) \ K) (verts H \ inside g)).card ≤
      2 + 3 * ((H \ edges k g) \ K).card := by
  let J := (H \ edges k g) \ K
  let V := verts H \ inside g
  have hbase : (positions (edges k g) V).card ≤ 2 := by
    unfold positions edges
    rw [card_sigma,sum_image (labels_inj hg k),← (edge_table k).2]
    apply sum_le_sum
    intro e _
    refine le_trans (card_le_card ?_) (card_image_le (f := g) (s := e \ interior))
    intro x hx
    obtain ⟨hme,hx⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hme
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun h =>
      (mem_sdiff.mp hx).2 (mem_image_of_mem _ h)⟩)
  have hj : (positions J V).card ≤ 3 * J.card := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ V).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e hm => (card_le_card inter_subset_left).trans
        (h3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1)
    simpa [mul_comm] using h
  have hsub : positions ((H ∪ K) \ K) V ⊆ positions (edges k g) V ∪ positions J V := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_cases hm : p.1 ∈ edges k g
    · exact mem_union_left _ (mem_sigma.mpr ⟨hm,hx⟩)
    exact mem_union_right _ (mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp he).resolve_right hn,hm⟩,hn⟩,hx⟩)
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add hbase hj)

/-- Simultaneous transfer, charging the two end positions only once.
The number of discarded old edges ignores the new triple even when it
is absent from K. -/
theorem transfer_family (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hk : K ⊆ swap (del H (inside g)) f l (g i) (g j) t)
    {P : Finset (Occ α)} (hp : Family O K P) :
    Family H H P ∧ amount K P ≤ amount H P + 2 + 3 * ((H \ edges k g) \ K).card := by
  have tr := fun a ha => transfer_occ ar hb d hk (hp.1 a ha)
  refine ⟨⟨fun a ha => (tr a ha).1,hp.2⟩,?_⟩
  obtain ⟨D,hdis,hD⟩ := charges (F := Prod.fst) (show K ⊆ H ∪ K from subset_union_right)
    (fun a ha => (hp.1 a ha).2.1) hp.2
  have he : amount (H ∪ K) P + (P.biUnion D).card = amount K P := by
    unfold amount total
    rw [card_biUnion hdis, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (hD a ha).2
  have hs : P.biUnion D ⊆ positions ((H ∪ K) \ K) (verts H \ inside g) := by
    intro p hm
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hm
    obtain ⟨he,hz⟩ := mem_sigma.mp ((hD a ha).1 hpa)
    exact mem_sigma.mpr ⟨he,inter_subset_inter (Subset.refl _) (tr a ha).2 hz⟩
  have hbnd := (card_le_card hs).trans (exterior_bound hg h3 K k)
  have hmono : amount (H ∪ K) P ≤ amount H P := by
    apply sum_le_sum
    intro a ha
    have hle : positions (H \ a.1) a.2 ⊆ positions ((H ∪ K) \ a.1) a.2 := by
      intro p h
      obtain ⟨he,hx⟩ := mem_sigma.mp h
      obtain ⟨he,hb⟩ := mem_sdiff.mp he
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ he,hb⟩,hx⟩
    exact Nat.sub_le_sub_left (card_le_card hle) _
  omega


/-- The new leaf and its neighbor cannot occur together in a minimum.
This holds even for every reduction retaining the new edge. -/
theorem Data.incompatible (d : Data G f l x y t)
    (hk : K ⊆ swap G f l x y t) (ht : {t,x,y} ∈ K) : ¬ Compatible K := by
  intro h
  obtain ⟨T,hT,hsub⟩ := h t (mem_verts_of_mem ht (by simp)) x (mem_verts_of_mem ht (by simp))
  have htv : t ∈ T := hsub (by simp)
  have hxv : x ∈ T := hsub (by simp)
  have htr : IsTransversal K (T.erase t) := by
    intro e he
    by_cases hm : t ∈ e
    · have heq := card_le_one.mp d.t_leaf e (mem_filter.mpr ⟨hk he,hm⟩)
        {t,x,y} (mem_filter.mpr ⟨hk ht,by simp⟩)
      rw [heq]
      exact ⟨x,mem_inter.mpr ⟨by simp,mem_erase.mpr ⟨d.tx.symm,hxv⟩⟩⟩
    obtain ⟨z,hz⟩ := hT.1 e he
    obtain ⟨hze,hzt⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hze,mem_erase.mpr ⟨fun h => hm (h ▸ hze),hzt⟩⟩⟩
  have := tau_le_card htr
  have := card_erase_lt_of_mem htv
  have := hT.2
  omega

/-- Once the whole substitution satisfies Core, the maximizing packing
is exactly one intact block. -/
theorem rigid (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hne : ∀ e ∈ H, e.Nonempty)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4)
    (hval : 2 ≤ value unitCost H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    Core unitCost O M → ∀ P, Maximizing O M P →
      value unitCost H = 2 ∧ value unitCost M = 2 ∧
      ∃ b : Occ α, P = {b} ∧ score M b.1 b.2 = 2 := by
  intro M hcore P hp
  obtain ⟨hf,hl⟩ := transfer_family ar hb hg h3 d (Subset.refl _) hp.1
  have hs : H \ edges k g ⊆ M := by
    rw [← delete_base ar hb]
    exact subset_insert _ _
  have hsz : ((H \ edges k g) \ M).card = 0 := by
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty]
  have hle : amount M P ≤ 2 := by
    change amount M P ≤ amount H P + 2 + 3 * ((H \ edges k g) \ M).card at hl
    rw [hz _ hf,hsz] at hl
    simpa using hl
  have hv : value unitCost H ≤ value unitCost M := potential ar hg hb hne hd d
  obtain ⟨hbound,hint⟩ := hcore P hp
  have hbnd := hbound.resolve_right fun h =>
    d.incompatible (Subset.refl _) (mem_insert_self _ _) h.2.2
  have heq : excess (value unitCost M) (amount M P) = 2 := by
    unfold excess at *
    omega
  have hscores := hint heq
  have ham : amount M P = P.card * 2 := by
    unfold amount total
    rw [sum_congr rfl hscores,sum_const,smul_eq_mul]
  unfold excess at heq
  obtain ⟨b,hb⟩ := card_eq_one.mp (show P.card = 1 by omega)
  exact ⟨by omega,by omega,b,hb,hscores b (by rw [hb]; simp)⟩

end JSP621.Leaf
