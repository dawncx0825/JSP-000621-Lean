module
public import JSP621.P3Bare
public import JSP621.ThreeLinks

/-!
Reserve one of the four links. On a one-slot component no point of a
contact can be prescribed together with every other point of the component.
If all three blocks are defective, distinct-block compatibility forces
six distinct links, a contradiction.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α}
  {Q : Finset (Occ α)} {x : α} {c : System α → ℕ}

theorem P3Cut.strict (d : P3Cut H x K c) (hx : x ∈ verts H) : K ⊂ H :=
  lt_of_le_of_lt d.sub (del_strict hx)

theorem BareCut.matching_at (d : BareCut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H) :
    ∀ X ⊆ comps K, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links H)).card := by
  intro X hX ne
  exact strict_matching h.co h.hn h.cr X c ne
    (fun C hc => ⟨nonempty_of_mem_comps (hX hc),
      lt_of_le_of_lt (isClosedIn_of_mem_comps (hX hc)).1 (d.strict hx)⟩)
    (fun _ ha _ hb n => disjoint_verts_of_comps (hX ha) (hX hb) n)
    (fun C hc => (d.sharp C (hX hc)).2.1.capacity)

theorem BareCut.sat_at (d : BareCut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) :
    (H \ K).card = 4 ∧ (comps K).biUnion (links H) = H \ K ∧
      (incidences H K).card ≤ 9 ∧ ((incidences H K).card = 9 → deg H x = 3) := by
  have he := card_eq_card_del_add_deg H x
  have hk := card_sdiff_add_card_eq_card d.sub
  have hs := card_sdiff_add_card_eq_card (d.strict hx).1
  have count : (H \ K).card = 4 ∧ (incidences H K).card ≤ 9 ∧
      ((incidences H K).card = 9 → deg H x = 3) := by
    have := d.pos
    rcases d.cases with ⟨_,e,_⟩|he'|he'
    · have : (del H {x} \ K).card = 0 := by simp [e]
      omega
    · omega
    omega
  have ne : (comps K).Nonempty := by
    by_contra! no
    rw [no,sum_empty] at sat
    contradiction
  have := d.matching_at h hx _ (Subset.refl _) ne
  exact ⟨count.1,eq_of_subset_of_card_le (surviving_links H K) (by omega),count.2⟩

theorem BareCut.no_cover_at (d : BareCut H x K c) (h : EssentialStage H x) (_hx : x ∈ verts H)
    {U : System α → Finset α} (hu : ∀ C ∈ comps K, IsTauSet C (U C))
    (hit : ∀ e ∈ H \ K, ∃ C ∈ comps K, (e ∩ U C).Nonempty) : False := by
  have hn := (h.adm.mono d.sub).edges_nonempty
  have tr : IsTransversal H ((comps K).biUnion U) := by
    intro e he
    have localHit : ∃ C ∈ comps K, (e ∩ U C).Nonempty := by
      by_cases ek : e ∈ K
      · obtain ⟨C,hc,ec⟩ := mem_biUnion.mp
          (show e ∈ (comps K).biUnion id by rw [biUnion_comps hn];exact ek)
        exact ⟨C,hc,(hu C hc).1 _ ec⟩
      exact hit e (mem_sdiff.mpr ⟨he,ek⟩)
    obtain ⟨C,hc,y,hy⟩ := localHit
    exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_biUnion.mpr ⟨C,hc,(mem_inter.mp hy).2⟩⟩⟩
  have le := (tau_le_card tr).trans card_biUnion_le
  rw [sum_congr rfl (fun C hc => (hu C hc).2),← tau_eq_sum_comps hn,d.drop] at le
  omega

/-- The reserved link may also be the extra edge of a critical reduction. -/
theorem BareCut.reserve_off (d : BareCut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) (hc : C ∈ comps K) (one : c C = 1)
    {p : Position α} (hp : p ∈ incidences H C) :
    ∃ q ∈ incidences H C, q.1 ≠ p.1 ∧
      ∀ t ∈ incidences H C, t.1 = p.1 → ¬ CanPrescribe C {t.2,q.2} := by
  by_contra! joint
  obtain ⟨count,all,_⟩ := d.sat_at h hx sat
  have hl : p.1 ∈ (comps K).biUnion (links H) :=
    mem_biUnion.mpr ⟨C,hc,by rw [link_positions];exact mem_image_of_mem _ hp⟩
  obtain ⟨f,inj,hf⟩ := strict_reserve (links H) c hl (d.matching_at h hx)
    (by rw [all,count,sat])
  let D := ((comps K).biUnion (links H)).erase p.1
  let V := fun A : System α => D.attach.filter fun i => (f i).1 = A
  let W := fun A : System α => (V A).image Subtype.val
  have cap : ∀ A, (W A).card ≤ c A := by
    intro A
    have bound : (V A).card ≤ (range (c A)).card := by
      apply card_le_card_of_injOn (fun i => (f i).2)
      · intro i hi
        have eq : (f i).1 = A := (mem_filter.mp hi).2
        exact mem_range.mpr (eq ▸ (hf i).2.2)
      intro i hi j hj ij
      have ei : (f i).1 = A := (mem_filter.mp hi).2
      have ej : (f j).1 = A := (mem_filter.mp hj).2
      exact inj (Sigma.ext (ei.trans ej.symm) (heq_of_eq ij))
    exact card_image_le.trans (by rw [card_range] at bound; exact bound)
  have sub : ∀ A, W A ⊆ links H A := by
    intro A e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← (show (f i).1 = A from (mem_filter.mp hi).2)]
    exact (hf i).2.1
  have can : ∀ A ∈ comps K, ∃ T, IsTauSet A T ∧ IsTransversal (W A) T ∧
      (A = C → (p.1 ∩ T).Nonempty) := by
    intro A ha
    by_cases eq : A = C
    · subst A
      rcases (W C).eq_empty_or_nonempty with hw|hw
      · have kn := (h.adm.mono d.sub).edges_nonempty
        obtain ⟨T,ht,hm⟩ := (d.critical.component kn hc).available
          (fun _ he => kn _ ((isClosedIn_of_mem_comps hc).1 he)) (point_mem hp)
        exact ⟨T,ht,by simp [hw,IsTransversal],fun _ => ⟨p.2,mem_inter.mpr
          ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hm⟩⟩⟩
      obtain ⟨e,ew⟩ := card_eq_one.mp (show (W C).card = 1 by
        have := cap C;have := hw.card_pos;omega)
      have hw' : e ∈ W C := by rw [ew];simp
      have ne : e ≠ p.1 := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp hw'
        exact (mem_erase.mp i.property).1
      have el := sub C hw'
      rw [link_positions] at el
      obtain ⟨q,hq,rfl⟩ := mem_image.mp el
      obtain ⟨t,ht,te,T,hT,hm⟩ := joint q hq ne
      refine ⟨T,hT,?_,fun _ => ⟨t.2,mem_inter.mpr
        ⟨te ▸ (mem_inter.mp (mem_sigma.mp ht).2).1,hm (by simp)⟩⟩⟩
      intro g hg
      rw [ew,mem_singleton] at hg
      exact ⟨q.2,mem_inter.mpr ⟨hg.symm ▸ (mem_inter.mp (mem_sigma.mp hq).2).1,hm (by simp)⟩⟩
    obtain ⟨T,ht,hm⟩ := (d.sharp A ha).2.1.capacity _ (sub A) (cap A)
    exact ⟨T,ht,hm,fun h => (eq h).elim⟩
  choose! U hu using can
  apply d.no_cover_at h hx (U:=U) (fun A ha => (hu A ha).1)
  intro e he
  by_cases eq : e = p.1
  · subst e
    exact ⟨C,hc,(hu C hc).2.2 rfl⟩
  let i : ↥D := ⟨e,mem_erase.mpr ⟨eq,all.symm ▸ he⟩⟩
  exact ⟨_,(hf i).1,(hu _ (hf i).1).2.1 e (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩)⟩

theorem BareCut.reserve_at (d : BareCut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) (hc : C ∈ comps K) (one : c C = 1)
    {p : Position α} (hp : p ∈ incidences H C)
    (joint : ∀ y ∈ verts C, CanPrescribe C {p.2,y}) : False := by
  obtain ⟨q,hq,_,bad⟩ := d.reserve_off h hx sat hc one hp
  exact bad p hp rfl (joint _ (point_mem hq))

theorem Robust.budget (rob : Robust H) (s : C ⊆ H) (hq : Maximizing H C Q) :
    amount C Q + Q.card ≤ (incidences H C).card :=
  contact_budget (F:=Prod.fst) s (fun a ha => (hq.1.1 a ha).2.1) hq.1.2
    (fun a ha => (hq.1.1 a ha).support) (fun a ha => rob a ((hq.1.1 a ha).mono s)) hq.2.1

theorem Robust.intact (rob : Robust H) (s : C ⊆ H) {a : Occ α}
    (ha : Valid H C a) (hs : score C a.1 a.2 = 2) :
    3 ≤ (positions (H \ C) a.2).card := by
  have hi := rob a (ha.mono s)
  rw [positions_add s ha.2.1] at hi
  unfold score at hs
  omega

theorem BareCut.not_single (d : BareCut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3)
    (hc : C ∈ comps K) (one : c C = 1) (high : 2 ≤ value unitCost C)
    (small : (incidences H C).card ≤ 6) :
    False := by
  have kn := (h.adm.mono d.sub).edges_nonempty
  have s : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 (d.strict hx)
  have r := d.critical.component kn hc
  have co := component_connected kn hc
  have cs := (isClosedIn_of_mem_comps hc).1.trans d.sub
  have ac := h.adm.mono cs
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have num := h.ih C cs r co Q hq
  have bud := rob.budget s.1 hq
  have count : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  have nn : 0 ≤ excess (value unitCost C) (amount C Q) := by unfold excess;omega
  have ip := weak_intact unitCost (fun _ _ => le_rfl) co ac.edges_nonempty r
    (fun _ he => (ac.1.card3 _ he).le) ((nonnegative_iff hq).mpr nn)
    (fun A ha => h.ih A (ha.1.trans cs)) Q hq.1
  have no : ∀ a ∈ Q, score C a.1 a.2 = 1 := by
    intro a ha
    have pos := hq.2.1 a ha
    have le : score C a.1 a.2 ≤ 2 := Nat.sub_le _ _
    by_contra neg
    have full : score C a.1 a.2 = 2 := by omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (positions (H \ C) a.2).card from
      lt_of_lt_of_le (by decide) (rob.intact s.1 (hq.1.1 a ha) full))
    exact d.reserve_at h hx sat hc one (positions_subset _ (hq.1.1 a ha).support hp)
      (ip a ha full _ (mem_inter.mp (mem_sigma.mp hp).2).2)
  have low := num.1.resolve_right (by
    intro alt
    have many := (d.sharp C hc).2.1.strict h.co h.hn h.cr s co.1
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (incidences H C).card by omega)
    exact d.reserve_at h hx sat hc one hp (alt.2.2 _ (point_mem hp)))
  have eq : amount C Q = Q.card := by
    unfold amount total
    rw [sum_congr rfl no,sum_const,smul_eq_mul,mul_one]
  have gap : excess (value unitCost C) (amount C Q) < 2 := by
    apply lt_of_le_of_ne low
    intro he
    unfold excess at low
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    have := num.2 he a ha
    have := no a ha
    omega
  unfold excess at gap
  have pairs := (h.step cs r co hq).raw_pairs nn
  have distinct := defect_distinct rob s.1 hq pairs no (by omega)
    (fun _ hp => d.reserve_off h hx sat hc one hp)
  have sub : links H C ⊆ (comps K).biUnion (links H) :=
    fun _ he => mem_biUnion.mpr ⟨C,hc,he⟩
  obtain ⟨cnt,all,_⟩ := d.sat_at h hx sat
  rw [all] at sub
  have := card_le_card sub
  omega

theorem P3Cut.matching_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H) :
    ∀ X ⊆ comps K, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links H)).card :=
  d.bare.matching_at h hx

theorem P3Cut.sat_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) :
    (H \ K).card = 4 ∧ (comps K).biUnion (links H) = H \ K ∧
      (incidences H K).card ≤ 9 ∧ ((incidences H K).card = 9 → deg H x = 3) :=
  d.bare.sat_at h hx sat

theorem P3Cut.no_cover_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    {U : System α → Finset α} (hu : ∀ C ∈ comps K, IsTauSet C (U C))
    (hit : ∀ e ∈ H \ K, ∃ C ∈ comps K, (e ∩ U C).Nonempty) : False :=
  d.bare.no_cover_at h hx hu hit

theorem P3Cut.reserve_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) (hc : C ∈ comps K) (one : c C = 1)
    {p : Position α} (hp : p ∈ incidences H C)
    (joint : ∀ y ∈ verts C, CanPrescribe C {p.2,y}) : False :=
  d.bare.reserve_at h hx sat hc one hp joint

theorem P3Cut.single_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3)
    (hc : C ∈ comps K) (one : c C = 1) (high : 2 ≤ value unitCost C)
    (small : (incidences H C).card ≤ 6) :
    value unitCost C = 2 ∧ (incidences H C).card = 6 ∧ ¬ LeafHit H C :=
  (d.bare.not_single h hx rob sat hc one high small).elim

theorem P3Cut.matching (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H) :
    ∀ X ⊆ comps K, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links H)).card :=
  d.matching_at (h.stage hx) hx

theorem P3Cut.sat (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) :
    (H \ K).card = 4 ∧ (comps K).biUnion (links H) = H \ K ∧
      (incidences H K).card ≤ 9 ∧ ((incidences H K).card = 9 → deg H x = 3) :=
  d.sat_at (h.stage hx) hx sat

theorem P3Cut.no_cover (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    {U : System α → Finset α} (hu : ∀ C ∈ comps K, IsTauSet C (U C))
    (hit : ∀ e ∈ H \ K, ∃ C ∈ comps K, (e ∩ U C).Nonempty) : False :=
  d.no_cover_at (h.stage hx) hx hu hit

theorem P3Cut.reserve (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (sat : ∑ C ∈ comps K, c C = 3) (hc : C ∈ comps K) (one : c C = 1)
    {p : Position α} (hp : p ∈ incidences H C)
    (joint : ∀ y ∈ verts C, CanPrescribe C {p.2,y}) : False :=
  d.reserve_at (h.stage hx) hx sat hc one hp joint

theorem P3Cut.single (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3)
    (hc : C ∈ comps K) (one : c C = 1) (high : 2 ≤ value unitCost C)
    (small : (incidences H C).card ≤ 6) :
    value unitCost C = 2 ∧ (incidences H C).card = 6 ∧ ¬ LeafHit H C :=
  d.single_at (h.stage hx) hx rob sat hc one high small

end JSP621.Score
