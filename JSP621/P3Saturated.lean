module
public import JSP621.P3Reserve

/-!
At four links and three slots, the larger component has two intact
blocks. One link can be given to its partner, and no choice of such a
link can remove three positions from the larger component.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K A B C : System α}
  {Q : Finset (Occ α)} {x : α} {c : System α → ℕ}

private theorem LeafHit.strict_at (leaf : LeafHit H C) (h : EssentialStage H x) (rob : Robust H)
    (s : C ⊆ del H {x}) (r : Critical C) (co : Connected C)
    {k : ℕ} (sh : Sharp H C k) :
    6 * value unitCost C < 2 * ((incidences H C).card : ℤ) + 3 * k := by
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have num := (h.ih C s r co Q hq).1.resolve_right
    (fun a => leaf.incompatible (h.adm.mono s) a.2.2)
  have pos := leaf.free.contact_lt rob (s.trans (del_subset _ _)) hq
  have cnt : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  unfold excess at num
  apply lt_of_le_of_ne sh.2.2.1
  intro tie
  have := (sh.2.2.2 tie).1
  omega

private theorem choose_positions {e : Finset α} {I J : Finset α}
    (ha : IsL3 H) (_he : e ∈ H) (few : (e ∩ verts B).card ≤ 2)
    (i : I ⊆ verts B) (j : J ⊆ verts B) (dis : Disjoint I J)
    (hi : 3 ≤ (positions (H \ B) I).card) (hj : 3 ≤ (positions (H \ B) J).card) :
    ∃ p ∈ positions (H \ B) I, ∃ q ∈ positions (H \ B) J,
      p.1 ≠ e ∧ q.1 ≠ e ∧ p.1 ≠ q.1 := by
  have left : ∀ V ⊆ verts B, 3 ≤ (positions (H \ B) V).card →
      ∃ p ∈ positions (H \ B) V, p.1 ≠ e := by
    intro V sub high
    by_contra! no
    have incl : positions (H \ B) V ⊆ positions {e} (verts B) := by
      intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      exact mem_sigma.mpr ⟨mem_singleton.mpr (no p hp),inter_subset_inter (Subset.refl _) sub hx⟩
    have := card_le_card incl
    rw [positions,positions,card_sigma,card_sigma,sum_singleton] at this
    unfold positions at high
    rw [card_sigma] at high
    omega
  obtain ⟨p,hp,pe⟩ := left I i hi
  obtain ⟨q,hq,qe⟩ := left J j hj
  by_contra! no
  have eq := no p hp q hq pe qe
  have sub : positions (H \ B) I ∪ positions (H \ B) J ⊆ positions {p.1,e} (verts B) := by
    intro r hr
    rcases mem_union.mp hr with h|h
    · refine mem_sigma.mpr ⟨?_,inter_subset_inter (Subset.refl _) i (mem_sigma.mp h).2⟩
      by_cases re : r.1 = e
      · simp [re]
      exact mem_insert.mpr (Or.inl ((no r h q hq re qe).trans eq.symm))
    refine mem_sigma.mpr ⟨?_,inter_subset_inter (Subset.refl _) j (mem_sigma.mp h).2⟩
    by_cases re : r.1 = e
    · simp [re]
    exact mem_insert.mpr (Or.inl (no p hp r h pe re).symm)
  have sep : Disjoint (positions (H \ B) I) (positions (H \ B) J) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp dis
      (mem_inter.mp (mem_sigma.mp h).2).2 (mem_inter.mp (mem_sigma.mp k).2).2
  have h := card_le_card sub
  rw [card_union_of_disjoint sep] at h
  have le : (positions {p.1,e} (verts B)).card ≤ 5 := by
    rw [positions,card_sigma,sum_pair pe]
    have := card_le_card (inter_subset_left (s₁:=p.1) (s₂:=verts B))
    have := ha.card3 p.1 (mem_sdiff.mp (mem_sigma.mp hp).1).1
    omega
  omega

private theorem double_cover (h : EssentialStage H x) (s : B ⊂ H) (sc : B ⊆ del H {x}) (co : Connected B) (cr : Critical B)
    (rob : Robust H) (high : value unitCost B = 3) (small : (incidences H B).card ≤ 7)
    {e : Finset α} (he : e ∈ H) (few : (e ∩ verts B).card ≤ 2)
    (card : ((links H B).erase e).card = 3) :
    ∃ T, IsTauSet B T ∧ IsTransversal ((links H B).erase e) T := by
  obtain ⟨Q,hq⟩ := exists_maximizing H B
  have num := h.ih B sc cr co Q hq
  have le := num.1.resolve_right (by intro h;omega)
  have bud := rob.budget s.1 hq
  have count : amount B Q ≤ 2 * Q.card := total_le_twice B Q Prod.fst Prod.snd
  unfold excess at le
  have gap2 : gap B Q = 2 := by unfold gap excess;omega
  have full := num.2 gap2
  have totalEq : amount B Q = Q.card * 2 := by
    unfold amount total
    rw [sum_congr rfl full,sum_const,smul_eq_mul]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show Q.card = 2 by omega)
  have ha : a ∈ Q := by rw [eq];simp
  have hb : b ∈ Q := by rw [eq];simp
  have va := hq.1.1 a ha
  have vb := hq.1.1 b hb
  obtain ⟨p,hp,q,hq',pe,qe,pq⟩ := choose_positions h.lin he few va.support vb.support
    (hq.1.2 ha hb ab) (rob.intact s.1 va (full _ ha)) (rob.intact s.1 vb (full _ hb))
  have hm : ({p.1,q.1} : System α) ⊆ (links H B).erase e := by
    rw [link_positions]
    exact insert_subset (mem_erase.mpr ⟨pe,mem_image_of_mem _
      (positions_subset _ va.support hp)⟩) (singleton_subset_iff.mpr (mem_erase.mpr
      ⟨qe,mem_image_of_mem _ (positions_subset _ vb.support hq')⟩))
  have rem := card_sdiff_add_card_eq_card hm
  rw [card_pair pq,card] at rem
  obtain ⟨g,eg⟩ := card_eq_one.mp
    (show ((links H B).erase e \ {p.1,q.1}).card = 1 by omega)
  have hg : g ∈ (links H B).erase e \ {p.1,q.1} := by rw [eg];simp
  obtain ⟨z,hz⟩ := (mem_filter.mp (mem_of_mem_erase (mem_sdiff.mp hg).1)).2
  have st := h.step sc cr co hq
  obtain ⟨T,ht,hit⟩ := st.two_arbitrary st.pairs gap2 st.hp.1 ha hb ab (full _ ha) (full _ hb)
    (mem_inter.mp (mem_sigma.mp hp).2).2 (mem_inter.mp (mem_sigma.mp hq').2).2
    (mem_inter.mp hz).2
  refine ⟨T,ht,?_⟩
  intro l hl
  by_cases lp : l ∈ ({p.1,q.1} : System α)
  · rcases mem_insert.mp lp with rfl|lp
    · exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hit (by simp)⟩⟩
    rw [mem_singleton.mp lp]
    exact ⟨q.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hq').2).1,hit (by simp)⟩⟩
  have lg : l ∈ (links H B).erase e \ {p.1,q.1} := mem_sdiff.mpr ⟨hl,lp⟩
  rw [eg,mem_singleton] at lg
  rw [lg]
  exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,hit (by simp)⟩⟩

theorem P3Cut.link_min_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (hc : C ∈ comps K) : c C < (links H C).card := by
  have := d.matching_at h hx {C} (singleton_subset_iff.mpr hc) (singleton_nonempty _)
  rwa [sum_singleton,singleton_biUnion] at this

theorem P3Cut.pos_min_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (hc : C ∈ comps K) : c C < (incidences H C).card :=
  (d.link_min_at h hx hc).trans_le (links_le_positions H C)

private theorem P3Cut.split_absurd (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3)
    (eq : comps K = {A,B}) (ne : A ≠ B) (one : c A = 1) (two : c B = 2)
    (high : value unitCost B = 3) (small : (incidences H B).card ≤ 7) : False := by
  have ha : A ∈ comps K := by rw [eq];simp
  have hb : B ∈ comps K := by rw [eq];simp
  have kn := (h.adm.mono d.sub).edges_nonempty
  obtain ⟨count,all,_⟩ := d.sat_at h hx sat
  rw [eq,biUnion_insert,singleton_biUnion] at all
  have low := d.link_min_at h hx hb
  have sub : links H B ⊆ H \ K := all ▸ subset_union_right
  have pick : ∃ e ∈ links H A, (links H B).erase e = (H \ K).erase e := by
    by_cases rev : H \ K ⊆ links H B
    · have each := d.link_min_at h hx ha
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (links H A).card by omega)
      exact ⟨e,he,by rw [Subset.antisymm sub rev]⟩
    obtain ⟨e,he⟩ := sdiff_nonempty.mpr rev
    obtain ⟨ek,eb⟩ := mem_sdiff.mp he
    have ea : e ∈ links H A := (mem_union.mp (all.symm ▸ ek : e ∈ links H A ∪ links H B)).resolve_right eb
    refine ⟨e,ea,eq_of_subset_of_card_le (erase_subset_erase _ sub) ?_⟩
    rw [card_erase_of_mem ek,erase_eq_of_notMem eb]
    omega
  obtain ⟨e,ea,erase⟩ := pick
  have ek : e ∈ H \ K := all ▸ mem_union_left (links H B) ea
  have eh := (mem_sdiff.mp ek).1
  obtain ⟨z,hz⟩ := (mem_filter.mp ea).2
  have zb : z ∉ verts B := disjoint_left.mp (disjoint_verts_of_comps ha hb ne) (mem_inter.mp hz).2
  have few : (e ∩ verts B).card ≤ 2 := by
    have less := card_lt_card (show e ∩ verts B ⊂ e from
      ⟨inter_subset_left,fun h => zb (mem_inter.mp (h (mem_inter.mp hz).1)).2⟩)
    rw [h.lin.card3 e eh] at less
    omega
  obtain ⟨T,ht,hit⟩ := double_cover h (lt_of_le_of_lt (isClosedIn_of_mem_comps hb).1 (d.strict hx))
    ((isClosedIn_of_mem_comps hb).1.trans d.sub) (component_connected kn hb)
    (d.critical.component kn hb) rob high small eh few
    (by rw [erase,card_erase_of_mem ek,count])
  rw [erase] at hit
  obtain ⟨S,hs,sz⟩ := (d.critical.component kn ha).available
    (fun _ he => kn _ ((isClosedIn_of_mem_comps ha).1 he)) (mem_inter.mp hz).2
  let U := fun D : System α => if D = A then S else T
  apply d.no_cover_at h hx (U:=U)
  · intro D hd
    rw [eq,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · simpa [U] using hs
    simpa [U,ne.symm] using ht
  intro g hg
  by_cases ge : g = e
  · subst g
    exact ⟨A,ha,z,mem_inter.mpr ⟨(mem_inter.mp hz).1,by simpa [U] using sz⟩⟩
  exact ⟨B,hb,by simpa [U,ne.symm] using hit g (mem_erase.mpr ⟨ge,hg⟩)⟩

private theorem P3Cut.split (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3)
    (eq : comps K = {A,B}) (ne : A ≠ B) (one : c A = 1) (two : c B = 2)
    (value4 : value unitCost K = 4) : False := by
  have ha : A ∈ comps K := by rw [eq];simp
  have hb : B ∈ comps K := by rw [eq];simp
  have kn := (h.adm.mono d.sub).edges_nonempty
  obtain ⟨_,_,cnt,leaf⟩ := d.sat_at h hx sat
  have vals := value_sum unitCost kn
  have pos := positions_bound H K
  rw [eq,sum_pair ne] at vals pos
  have sa := (d.sharp A ha).2.2.1
  have sb := (d.sharp B hb).2.2.1
  have la := d.pos_min_at h hx ha
  have lb := d.pos_min_at h hx hb
  have force : 2 ≤ value unitCost A → 6 ≤ (incidences H A).card := by
    intro high
    exact (d.single_at h hx rob sat ha one high (by omega)).2.1.ge
  have strict : (incidences H A).card = 6 → value unitCost A = 2 →
      6 * value unitCost B < 2 * ((incidences H B).card : ℤ) + 6 := by
    intro i6 p2
    have na := (d.single_at h hx rob sat ha one (by omega) i6.le).2.2
    obtain ⟨D,hd,hD⟩ := d.leaf (leaf (by omega))
    rw [eq,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact (na hD).elim
    have := hD.strict_at h rob ((isClosedIn_of_mem_comps hb).1.trans d.sub)
      (d.critical.component kn hb) (component_connected kn hb) (d.sharp _ hb)
    omega
  obtain ⟨_,high,_,small⟩ := P3.split_values
    (p:=value unitCost A) (q:=value unitCost B)
    (i:=(incidences H A).card) (k:=(incidences H B).card)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun p => by have := force p; omega) (fun i => strict (by omega))
  exact d.split_absurd h hx rob sat eq ne one two high (by omega)

/-- The two four-link rows are impossible. -/
theorem P3Cut.no_sat_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3) : False := by
  have value4 : value unitCost K = 4 := by
    rcases d.cases with h|h|h <;> omega
  have lo := sum_le_sum (s:=comps K) (f:=fun _ => 1) (g:=c) (fun C hc => by
    have := (d.sharp C hc).1; omega)
  have hi := sum_le_sum (s:=comps K) (f:=c) (g:=fun _ => 2) (fun C hc => by
    have := (d.sharp C hc).1; omega)
  rw [sum_const,smul_eq_mul,sat] at lo hi
  rcases (show (comps K).card = 2 ∨ (comps K).card = 3 by omega) with two|three
  · obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp two
    have ca := (d.sharp A (by rw [eq];simp)).1
    have cb := (d.sharp B (by rw [eq];simp)).1
    have slots := sat
    rw [eq,sum_pair ab] at slots
    rcases ca with ca|ca
    · exact d.split h hx rob sat eq ab ca (by omega) value4
    exact d.split h hx rob sat (eq.trans (pair_comm ..)) ab.symm (by omega) ca value4
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp three
  have ha : A ∈ comps K := by rw [eq];simp
  have hb : B ∈ comps K := by rw [eq];simp
  have hc : C ∈ comps K := by rw [eq];simp
  have kn := (h.adm.mono d.sub).edges_nonempty
  have count := (d.sat_at h hx sat).2.2.1
  have vals := value_sum unitCost kn
  have pos := positions_bound H K
  have slots := sat
  rw [eq,sum_insert (by simp [ab,ac]),sum_pair bc] at vals pos slots
  have ca := (d.sharp A ha).1
  have cb := (d.sharp B hb).1
  have cc := (d.sharp C hc).1
  have la := d.pos_min_at h hx ha
  have lb := d.pos_min_at h hx hb
  have lc := d.pos_min_at h hx hc
  exact P3.three_singles (p:=value unitCost A) (q:=value unitCost B) (r:=value unitCost C)
    (i:=(incidences H A).card) (k:=(incidences H B).card) (l:=(incidences H C).card)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun p => by have := d.single_at h hx rob sat ha (by omega) p (by omega); omega)
    (fun p => by have := d.single_at h hx rob sat hb (by omega) p (by omega); omega)
    (fun p => by have := d.single_at h hx rob sat hc (by omega) p (by omega); omega)

theorem P3Cut.clean_at (d : P3Cut H x K c) (h : EssentialStage H x) (hx : x ∈ verts H)
    (rob : Robust H) :
    deg H x = 3 ∧ K = del H {x} ∧ 1 ≤ ∑ C ∈ comps K, c C ∧
      (∑ C ∈ comps K, c C) ≤ 2 ∧ value unitCost K = 2 := by
  rcases d.cases with h'|h'|h'
  · exact (d.no_sat_at h hx rob h'.2.2.1).elim
  · exact (d.no_sat_at h hx rob h'.2.2.1).elim
  exact h'

theorem P3Cut.link_min (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (hc : C ∈ comps K) : c C < (links H C).card :=
  d.link_min_at (h.stage hx) hx hc

theorem P3Cut.pos_min (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (hc : C ∈ comps K) : c C < (incidences H C).card :=
  d.pos_min_at (h.stage hx) hx hc

theorem P3Cut.no_sat (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (rob : Robust H) (sat : ∑ C ∈ comps K, c C = 3) : False :=
  d.no_sat_at (h.stage hx) hx rob sat

theorem P3Cut.clean (d : P3Cut H x K c) (h : FirstQ H) (hx : x ∈ verts H)
    (rob : Robust H) :
    deg H x = 3 ∧ K = del H {x} ∧ 1 ≤ ∑ C ∈ comps K, c C ∧
      (∑ C ∈ comps K, c C) ≤ 2 ∧ value unitCost K = 2 :=
  d.clean_at (h.stage hx) hx rob

theorem FirstQ.p3_subcubic (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (x : α) (hx : x ∈ verts H) : deg H x ≤ 3 := by
  have rob := h.three_contacts z
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have := (h.step hp).sharp_bound rob hx
  by_contra! high
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.cl.1.mono (del_subset H {x})).edges_nonempty
  obtain ⟨c,d⟩ := h.p3_delete z eq hx (Or.inl (by omega)) hk tk ck
  have := d.clean h hx rob
  omega

theorem FirstQ.p3_clean (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (dx : deg H x = 3) (low : NearLow H x) :
    ∃ c, P3Cut H x (del H {x}) c ∧ (∑ C ∈ comps (del H {x}), c C) ≤ 2 ∧
      value unitCost (del H {x}) = 2 ∧ (incidences H (del H {x})).card = 6 := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.cl.1.mono (del_subset H {x})).edges_nonempty
  obtain ⟨c,d⟩ := h.p3_delete z eq hx (Or.inr ⟨dx,low⟩) hk tk ck
  obtain ⟨_,rfl,_,cnt,val⟩ := d.clean h hx (h.three_contacts z)
  exact ⟨c,d,cnt,val,by simpa [dx] using d.pos⟩

theorem FirstQ.p3_degrees (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3) :
    ∀ x ∈ verts H, deg H x = 2 ∨ deg H x = 3 := by
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have gap6 : 6 ≤ gap H P := by simp [gap,excess,z P hp.1,eq]
  intro x hx
  have := (h.step hp).no_leaf gap6 x hx
  have := h.p3_subcubic z eq x hx
  omega

theorem FirstQ.p3_select (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3) :
    ∃ x ∈ verts H, deg H x = 3 ∧ NearLow H x := by
  have a := h.cl.1
  have count := sum_deg_eq a.1
  have bounds := h.p3_degrees z eq
  have sp := sparse_count a h.cl.2.1 h.co.1
  have high : ∃ x ∈ verts H, 3 ≤ deg H x := by
    by_contra! no
    have low : ∀ x ∈ verts H, deg H x = 2 :=
      fun x hx => (bounds _ hx).resolve_right (by have := no x hx;omega)
    rw [sum_congr rfl low,sum_const,smul_eq_mul] at count
    have big : 4 ≤ H.card := by omega
    rw [ordinary_value] at eq
    apply P3.all_low (n:=(verts H).card) (m:=H.card) (t:=tau H)
    · omega
    · omega
    · have := h.cr.twice_tau a.edges_nonempty h.co;omega
    exact eq
  have low : ∃ x ∈ verts H, deg H x ≤ 2 := by
    by_contra! no
    have all : ∀ x ∈ verts H, deg H x = 3 :=
      fun x hx => (bounds _ hx).resolve_left (by have := no x hx;omega)
    rw [sum_congr rfl all,sum_const,smul_eq_mul] at count
    omega
  obtain ⟨x,hx,dx,near⟩ := mixed_edge h.co high low
  exact ⟨x,hx,(bounds x hx).resolve_left (by omega),near⟩

end JSP621.Score
