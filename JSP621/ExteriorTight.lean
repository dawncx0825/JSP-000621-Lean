module
public import JSP621.ExteriorLower
public import JSP621.Defect

/-! Section 9.2. A subcubic tight side has insufficient degree deficit
to contain the scored blocks required by a large potential. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H N X K J : System α} {a : Occ α}
  {Q : Finset (Occ α)}

private theorem two_ends (ha : Valid K K a) : (verts a.1 \ a.2).card = 2 := by
  have hv := ha
  obtain ⟨_,_,k,g,hg,he,hi⟩ := ha
  rw [hv.ends he hi hg,card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_left))]
  decide

theorem tight_no_intact (cl : ClassQ K) (tight : (verts K).card = K.card + 2)
    (ha : Valid K K a) : score K a.1 a.2 ≠ 2 := by
  intro hs
  have away := two_ends ha
  have inside := ha.seven
  have six := ha.six
  have out : (verts K \ a.2).card + a.2.card = (verts K).card :=
    card_sdiff_add_card_eq_card ha.support
  have ge := card_le_card (sdiff_subset_sdiff (verts_mono ha.2.1) (Subset.refl a.2))
  have rem := card_sdiff_add_card_eq_card ha.2.1
  have non : (K \ a.1).Nonempty := card_pos.mp (by omega)
  have h := cl.sub (show K \ a.1 ⊆ K from sdiff_subset)
  have := sparse_count h.1 h.2.1 non
  have dis : verts (K \ a.1) ⊆ verts K \ a.2 := by
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    obtain ⟨he,no⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_verts_of_mem he xe,
      fun xa => no ((ha.intact_iff hs he).mpr (not_disjoint_iff.mpr ⟨x,xe,xa⟩))⟩
  have := card_le_card dis
  omega

theorem scored_degree_bound (cl : InA K) (ha : Valid K K a) (p : 0 < score K a.1 a.2) :
    (∑ x ∈ a.2, deg K x) ≤ 17 := by
  have ends : 2 ≤ ∑ x ∈ verts a.1 \ a.2, deg a.1 x := by
    have lt : ∑ _x ∈ verts a.1 \ a.2, 1 ≤ ∑ x ∈ verts a.1 \ a.2, deg a.1 x :=
      sum_le_sum (fun _ hx => one_le_deg (mem_sdiff.mp hx).1)
    simpa [two_ends ha] using lt
  have inside : a.2 ⊆ verts a.1 := (show Valid K a.1 a from
    ⟨ha.1,Subset.refl _,ha.2.2⟩).support
  have eq := sum_sdiff (f := deg a.1) inside
  have all := sum_deg_eq (cl.mono ha.2.1).1
  rw [ha.six] at all
  have add := positions_add ha.2.1 (empty_subset _) a.2
  rw [sdiff_empty,sdiff_empty,incidence_degree,incidence_degree a.1] at add
  unfold score at p
  omega

theorem subcubic_few (cl : InA K) (sub : ∀ x ∈ verts K, deg K x ≤ 3)
    (hq : Maximizing K K Q) : 4 * Q.card + 3 * K.card ≤ 3 * (verts K).card := by
  let V := Q.biUnion Prod.snd
  have vs : V ⊆ verts K := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact (hq.1.1 _ ha).support hx
  have vc : V.card = Q.card * 7 := by
    unfold V
    rw [card_biUnion hq.1.2,sum_congr rfl (show ∀ a ∈ Q, a.2.card = 7 from
      fun _ ha => (hq.1.1 _ ha).seven),sum_const,smul_eq_mul]
  have le : (∑ x ∈ V, deg K x) ≤ Q.card * 17 := by
    unfold V
    rw [sum_biUnion hq.1.2,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ ha => scored_degree_bound cl (hq.1.1 _ ha) (hq.2.1 _ ha)
  have rest : ∑ x ∈ verts K \ V, deg K x ≤ ∑ _x ∈ verts K \ V, 3 :=
    sum_le_sum fun _ hx => sub _ (mem_sdiff.mp hx).1
  rw [sum_const,smul_eq_mul] at rest
  have := card_sdiff_add_card_eq_card vs
  have := sum_sdiff (f := deg K) vs
  have := sum_deg_eq cl.1
  omega

private theorem subcubic_sparse_connected (cl : ClassQ K) (size : (verts K).card ≤ K.card + 3)
    (pos : 2 ≤ value unitCost K) : Connected K := by
  refine ⟨?_,?_⟩
  · exact ne_empty_iff_nonempty.mp fun he => by simp [he,value,verts,tau_empty] at pos
  intro A B ha hb d eq
  subst K
  have ca := cl.sub (show A ⊆ A ∪ B from subset_union_left)
  have cb := cl.sub (show B ⊆ A ∪ B from subset_union_right)
  have := sparse_count ca.1 ca.2.1 ha
  have := sparse_count cb.1 cb.2.1 hb
  have := card_union_add_card_inter (verts A) (verts B)
  rw [verts_union,card_union_of_disjoint d] at size
  omega

theorem tight_subcubic_low (h : FirstQ H) (cl : ClassQ K) (sm : size K < size H)
    (ck : Critical K) (tight : (verts K).card = K.card + 2)
    (sub : ∀ x ∈ verts K, deg K x ≤ 3) (bad : ¬ Compatible K) : value unitCost K ≤ 1 := by
  by_contra! large
  have dk := subcubic_sparse_connected cl (by omega) (by omega)
  obtain ⟨Q,hq⟩ := exists_maximizing K K
  have core := h.smaller K cl sm K (Subset.refl _) ck dk Q hq
  have b := subcubic_few cl.1 sub hq
  have short : amount K Q ≤ Q.card := by
    have le : ∑ a ∈ Q, score K a.1 a.2 ≤ ∑ _a ∈ Q, 1 := by
      apply sum_le_sum
      intro a ha
      have := tight_no_intact cl tight (hq.1.1 _ ha)
      have mx : score K a.1 a.2 ≤ 2 := Nat.sub_le _ _
      omega
    simpa [amount,total] using le
  have bound := core.1.resolve_right (fun h => bad h.2.2)
  unfold excess at bound
  omega

private theorem ext_critical_tight (h : FirstQ H) (lin : IsL3 N) (sn : size N ≤ size H)
    (cl : ClassQ X) (xj : X ⊂ J) (jn : J ⊆ N) (cj : Critical J) (dj : Connected J)
    (lk : (links J X).card ≤ 2) (tight : (verts X).card = X.card + 2)
    (sub : ∀ x ∈ verts X, deg X x ≤ 3)
    (hk : K ⊆ X) (ck : Critical K) (few : (X \ K).card ≤ 1)
    (gain : 2 + 2 * ((X \ K).card : ℤ) ≤ value unitCost K) : False := by
  have ve := card_le_card (verts_mono hk)
  have ce := card_sdiff_add_card_eq_card hk
  have ck' := cl.sub hk
  have dk := subcubic_sparse_connected ck' (by omega) (by omega)
  have kn : K ⊂ N := lt_of_lt_of_le (lt_of_le_of_lt hk xj) jn
  obtain ⟨Q,hq⟩ := exists_maximizing K K
  have core := h.smaller K ck' ((size_strict kn).trans_le sn) K (Subset.refl _) ck dk Q hq
  have b := subcubic_few ck'.1 (fun x hx =>
    (E757.deg_mono hk x).trans (sub _ (verts_mono hk hx))) hq
  have fewBlocks : Q.card ≤ 2 := by omega
  have low : amount K Q ≤ 2 * Q.card := total_le_twice K Q Prod.fst Prod.snd
  have bound := core.1
  unfold excess at bound
  have full : K = X := eq_of_subset_of_card_le hk (by rcases bound with a|a <;> omega)
  subst K
  have pair : Compatible X := by
    by_contra bad
    have := tight_subcubic_low h cl ((size_strict kn).trans_le sn) ck tight sub bad
    omega
  have jn' : ∀ e ∈ J, e.Nonempty := fun _ he =>
    card_pos.mp (by rw [lin.card3 _ (jn he)];decide)
  have cap := (compatible_slots (one ck cl.1.edges_nonempty J) pair).capacity
  have contradiction : 2 < (links J X).card := by
    simpa using strict_matching dj jn' cj {X} (fun _ => 2) (singleton_nonempty _)
      (by simpa using And.intro dk.1 xj) (by simp) (by simpa using cap)
  omega

theorem exterior_tight (h : FirstQ H) (lin : IsL3 N) (cr : Critical N) (co : Connected N)
    (rob : Robust N) (sn : size N ≤ size H) (cl : ClassQ X) (xj : X ⊂ J) (jn : J ⊆ N)
    (cj : Critical J) (dj : Connected J) (pos : (incidences N X).card ≤ 6)
    (lk : (links J X).card ≤ 2) (tight : (verts X).card = X.card + 2)
    (sub : ∀ x ∈ verts X, deg X x ≤ 3) (heavy : 2 ≤ value unitCost X) : False := by
  have hn : ∀ e ∈ J, e.Nonempty := fun _ he => card_pos.mp (by rw [lin.card3 _ (jn he)];decide)
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have kn := (cl.1.mono hk).edges_nonempty
  have gain : 2 + 2 * ((X \ K).card : ℤ) ≤ value unitCost K := by
    have := card_le_card (verts_mono hk)
    have := card_sdiff_add_card_eq_card hk
    rw [ordinary_value] at heavy ⊢
    omega
  apply ext_critical_tight h lin sn cl xj jn cj dj lk tight sub hk ck _ gain
  have xn : X ⊂ N := lt_of_lt_of_le xj jn
  choose! c hc using fun C (hc : C ∈ comps K) =>
    exterior_charge h lin cr co rob sn (cl.sub ((isClosedIn_of_mem_comps hc).1.trans hk))
      (lt_of_le_of_lt ((isClosedIn_of_mem_comps hc).1.trans hk) xn)
      (ck.component kn hc) (component_connected kn hc)
  have cap : ∑ C ∈ comps K, c C < 2 + (X \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he|ne
    · rw [he,sum_empty]
      omega
    have strict := strict_matching dj hn cj _ c ne
      (fun C hm => ⟨nonempty_of_mem_comps hm,lt_of_le_of_lt
        ((isClosedIn_of_mem_comps hm).1.trans hk) xj⟩)
      (fun _ hu _ hv => disjoint_verts_of_comps hu hv)
      (fun C hm => (show Slots J C (c C) from fun U us =>
        (hc _ hm).2.1 U (fun _ hu => by
          obtain ⟨he,hz⟩ := mem_sigma.mp (us hu)
          exact mem_sigma.mpr ⟨sdiff_subset_sdiff jn (Subset.refl _) he,hz⟩)).capacity)
    exact (strict.trans_le (links_bound J K)).trans_le
      (((card_le_card (exterior_links hk)).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right lk _))
  have sm := sum_le_sum (s := comps K) (fun _ hm => (hc _ hm).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at sm
  have hi := positions_bound N K
  have hp := exterior_pos lin xn.1 hk
  omega

end JSP621.Score
