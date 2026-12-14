module
public import JSP621.MarkTransfer
public import JSP621.MarkGain
public import JSP621.MarkSides

/-!
Sum the component estimates after insertion of two marked demands.
Only an excess bound of four is used on components containing a demand.
All other components inherit the original weights and ordinary labels.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K M O G C : System α} {a b : Occ α}
  {f j : Finset α} {u v x y p q : α}

/-- An equal-cost reduction gains at least two per deleted edge. -/
theorem mark_reduction_gain (w : Finset α → ℕ) (hw : ∀ e ∈ M, 2 ≤ w e)
    (hk : K ⊆ M) (ht : tau K = tau M) (hg : G ⊆ M) :
    value w M + 2 * ((G \ K).card : ℤ) ≤ value w K := by
  have hr : ∑ _e ∈ M \ K, (2 : ℤ) ≤ ∑ e ∈ M \ K, (w e : ℤ) :=
    sum_le_sum fun e he => by exact_mod_cast hw _ (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at hr
  have := sum_sdiff (f := fun e => (w e : ℤ)) hk
  have := card_le_card (verts_mono hk)
  have := card_le_card (sdiff_subset_sdiff hg (Subset.refl K))
  unfold value
  omega

/-- A side is charged by the weak slot bound with no loss of ordinary
labels when they are restricted to the exterior. -/
theorem mark_side_charge (w w' : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (cr : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (agree : ∀ e ∈ G, w' e = w e) (hs : C ⊆ G) (hh : C ⊂ H)
    (hcc : Critical C) (hconn : Connected C) :
    ∃ (Q : Finset (Occ α)) (c : ℕ), Family (O ∩ G) C Q ∧ Slots H C c ∧
      2 * value w' C ≤ (amount H Q : ℤ) + c + (incidences H C).card := by
  obtain ⟨Q,hq⟩ := exists_maximizing O C
  have hf : Family (O ∩ G) C Q := by
    refine ⟨?_,hq.1.2⟩
    intro d hd
    have hv := hq.1.1 d hd
    exact ⟨subset_inter hv.1 (hv.2.1.trans hs),hv.2⟩
  obtain ⟨c,hslots,hle⟩ := weak_piece w hc hne cr hh hconn.1
    hcc (ih C hh hcc hconn) hq (fun hnn =>
      weak_intact w (fun e he => hw e (hh.1 he)) hconn (fun e he => hne e (hh.1 he))
        hcc (fun e he => h3 e (hh.1 he)) hnn
        (fun D hd => ih D (lt_trans hd hh)) Q hq.1)
    (b := 0) (by decide) (by simp)
  have he : value w' C = value w C := by
    unfold value
    congr 1
    exact sum_congr rfl fun e he => by rw [agree e (hs he)]
  exact ⟨Q,c,hf,hslots,by simpa [he] using hle⟩

/-- Each mark belongs to at most one component. Sum four per special
component, plus at most one slot beyond the old-edge count on the sides. -/
theorem mark_capacity (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (cr : Critical H)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K)
    (hkn : ∀ e ∈ K, e.Nonempty)
    (c : System α → ℕ)
    (hsp : ∀ C ∈ comps K, (armEdge f u p ∈ C ∨ armEdge j v q ∈ C) → c C = 4)
    (hside : ∀ C ∈ comps K, armEdge f u p ∉ C → armEdge j v q ∉ C → Slots H C (c C)) :
    (∑ C ∈ comps K, c C) ≤ (exterior H a b \ K).card + 9 := by
  let U := (comps K).filter (fun C => armEdge f u p ∈ C ∨ armEdge j v q ∈ C)
  have hu : U ⊆ comps K := filter_subset _ _
  have hbound : U.card ≤ 2 := by
    have one : ∀ e, ((comps K).filter (e ∈ ·)).card ≤ 1 := by
      intro e
      apply card_le_one.mpr
      intro C hC D hD
      obtain ⟨hC,he⟩ := mem_filter.mp hC
      obtain ⟨hD,he'⟩ := mem_filter.mp hD
      by_contra h
      exact disjoint_left.mp (disjoint_of_comps hkn hC hD h) he he'
    have split : U ⊆ (comps K).filter (armEdge f u p ∈ ·) ∪
        (comps K).filter (armEdge j v q ∈ ·) := by
      intro C hC
      obtain ⟨hC,h⟩ := mem_filter.mp hC
      exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hC,h⟩)
        (fun h => mem_filter.mpr ⟨hC,h⟩))
    exact ((card_le_card split).trans (card_union_le _ _)).trans
      (Nat.add_le_add (one _) (one _))
  have hsum : (∑ C ∈ U, c C) ≤ 8 := by
    rw [sum_congr rfl (show ∀ C ∈ U, c C = 4 from fun C hC =>
      hsp C (hu hC) (mem_filter.mp hC).2),sum_const,smul_eq_mul]
    omega
  have sides : ∀ C ∈ comps K \ U, armEdge f u p ∉ C ∧ armEdge j v q ∉ C := by
    intro C hC
    obtain ⟨hC,hn⟩ := mem_sdiff.mp hC
    exact not_or.mp (fun h => hn (mem_filter.mpr ⟨hC,h⟩))
  have hl := mark_slots s r hk ha hb hc hne cr (comps K \ U) sdiff_subset sides c
    (fun C hC => hside C (mem_sdiff.mp hC).1 (sides C hC).1 (sides C hC).2)
  rw [← sum_sdiff (f := c) hu]
  exact (Nat.add_le_add hl hsum).trans (by omega)

theorem mark_aggregate (s : Blocked O H a b f j u v x y) (r : Replacement H a b f j u v p q)
    (w' : Finset α → ℕ) (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty)
    (cr : Critical H) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ha : armEdge f u p ∈ K) (hb : armEdge j v q ∈ K)
    (hkn : ∀ e ∈ K, e.Nonempty) (Q : System α → Finset (Occ α)) (c : System α → ℕ)
    (hsp : ∀ C ∈ comps K, (armEdge f u p ∈ C ∨ armEdge j v q ∈ C) → c C = 4)
    (hside : ∀ C ∈ comps K, armEdge f u p ∉ C → armEdge j v q ∉ C → Slots H C (c C))
    (hloc : ∀ C ∈ comps K, 2 * value w' C ≤ (amount H (Q C) : ℤ) + c C +
      (markPositions a b p q (exterior H a b) K (verts C)).card) :
    2 * value w' K ≤ (∑ C ∈ comps K, (amount H (Q C) : ℤ)) + 11 +
      4 * ((exterior H a b \ K).card : ℤ) := by
  have hs := sum_le_sum hloc
  have hu := mark_capacity s r hc hne cr hk ha hb hkn c hsp hside
  have hv := mark_total s r h3 hk
  rw [← mul_sum,value_sum _ hkn,sum_add_distrib,sum_add_distrib,
    ← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum] at hs
  rw [← Nat.cast_sum]
  omega

/-- Two inserted demands of additional weight at most one apiece
cannot both lie in components of excess at most four. This includes
the case of a single component containing both demands. -/
theorem mark_impossible (s : Blocked O H a b f j u v x y)
    (r : Replacement H a b f j u v p q) (w w' : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (cr : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (agree : ∀ e ∈ exterior H a b, w' e = w e)
    (wa : w' (armEdge f u p) ≤ w f + 1) (wb : w' (armEdge j v q) ≤ w j + 1) :
    let G := exterior H a b
    let A := armEdge f u p
    let B := armEdge j v q
    let M := replaceTwo H a b A B
    (∀ e ∈ M, 2 ≤ w' e) → ∀ K ⊆ M, tau K = tau M → Critical K →
      (∀ C ∈ comps K, A ∈ C ∨ B ∈ C → ∃ Q, Maximizing (O ∩ G) C Q ∧
        excess (value w' C) (amount C Q) ≤ 4) → False := by
  intro G A B M hw' K hk ht ck hspec
  obtain ⟨ha,hb⟩ := r.essential hne hk ht
  have hkn : ∀ e ∈ K, e.Nonempty := by
    intro e he
    have hm := hk he
    simp only [M,replaceTwo,mem_insert] at hm
    rcases hm with he|he|he
    · rw [he]
      exact insert_nonempty _ _
    · rw [he]
      exact insert_nonempty _ _
    exact hne e ((del_subset H _) he)
  have aux : ∀ C ∈ comps K, ∃ (Q : Finset (Occ α)) (c : ℕ), Family (O ∩ G) C Q ∧
      ((A ∈ C ∨ B ∈ C) → c = 4) ∧ (A ∉ C → B ∉ C → Slots H C c) ∧
      2 * value w' C ≤ (amount H Q : ℤ) + c + (markPositions a b p q G K (verts C)).card := by
    intro C hC
    by_cases h : A ∈ C ∨ B ∈ C
    · obtain ⟨Q,hq,he⟩ := hspec C hC h
      have hs := restored_score s r h3 hk ha hb hC hq.1
      refine ⟨Q,4,hq.1,fun _ => rfl,fun h1 h2 => (h.elim h1 h2).elim,?_⟩
      unfold excess at he
      unfold G
      omega
    obtain ⟨hnA,hnB⟩ := not_or.mp h
    obtain ⟨hs,hsub,hpos'⟩ := mark_side s r hk ha hb hC hnA hnB
    obtain ⟨Q,c,hq,hslots,hl⟩ := mark_side_charge w w' hw hc hne cr h3 ih agree hs hsub
      (ck.component hkn hC) (component_connected hkn hC)
    have := card_le_card hpos'
    refine ⟨Q,c,hq,fun h' => (h h').elim,fun _ _ => hslots,?_⟩
    unfold G
    omega
  choose! Q c hQ using aux
  have upper := mark_aggregate s r w' hc hne cr h3 hk ha hb hkn Q c
    (fun C hC => (hQ C hC).2.1) (fun C hC => (hQ C hC).2.2.1) (fun C hC => (hQ C hC).2.2.2)
  have restored := restored_total s r hk hpos (Q := Q) (fun C hC => (hQ C hC).1)
  have gain : value w H + 5 ≤ value w' M := r.gain hne w w' hw agree wa wb
  have hold : exterior H a b ⊆ M := (subset_insert _ _).trans (subset_insert _ _)
  have lower := mark_reduction_gain w' hw' hk ht hold
  omega

end JSP621.Score
