import SmallCore
import JSP621.DegreeBudget

/- This uses the finite certificates from Pan Arabica Systems.
The classification step follows Tables.facts17 (Finish17.lean, by Ada Folio
and Andre N.). The two block witnesses are checked directly on each row. -/
namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
open PA757.Review.Tables

variable {O C : System ℝ}
namespace Check17

private theorem listed (a : Admissible C) (c : Connected C) (b : slack C = 0)
    (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7) :
    Shown cell17_Rows C := by
  have cf := cut_free a.ha a.hs (by omega) c
  have v : Psi.Vector C 17 13 7 := ⟨n,m,t⟩
  have s : Tables.Instance C 17 13 7 := ⟨a.ha,cf,n.ge,m.symm,t.ge,by omega⟩
  by_cases d : Subcubic C
  · have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
    exact certify.sound s plain_verified (plain_charts (rooted17 al cf v))
  obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) d
  exact certify.sound s raised_verified (raised17 a c b n dx)

private def indexed (G : Grid) : System ℕ := (G.map List.toFinset).toFinset

private abbrev check (G : Grid) (k : Fin 3) (p : ℕ → ℕ) :=
  (ends ∪ interior).image p ⊆ range 17 ∧
  ((ends ∪ interior).image p).card = (ends ∪ interior).card ∧
  edges k p ⊆ indexed G ∧
  Disjoint (verts (indexed G \ edges k p)) (inside p)

private def label (l : List ℕ) (i : ℕ) := l[i]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rows {G : Grid} (h : G ∈ cell17_Rows) :
    bounded 17 G ∧ ∃ k : Fin 3, ∃ p : ℕ → ℕ, ∃ l : Fin 3, ∃ q : ℕ → ℕ,
      check G k p ∧ check G l q ∧ Disjoint (inside p) (inside q) := by
  simp only [cell17_Rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,1,0,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,2,0,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,0,1,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      1,label [0,0,1,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      1,label [0,0,2,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,1,label [0,1,2,8,6,7,9,5,3,4],
      1,label [0,0,1,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,2,label [0,1,2,5,8,3,6,4,9,7],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      2,label [0,0,2,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,1,label [0,1,2,8,6,7,9,5,3,4],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩

private theorem transport {G : Grid} {k : Fin 3} {p : ℕ → ℕ} {f : ℕ → ℝ}
    (h : check G k p) (hf : Chart C G 17 f) (sub : C ⊆ O) :
    ∃ u : Occ ℝ, Valid O C u ∧ score C u.1 u.2 = 2 ∧ u.2 = (inside p).image f := by
  obtain ⟨hr,hc,hs,hd⟩ := h
  have bound : ∀ i ∈ ends ∪ interior, p i ∈ range 17 :=
    fun i hi => hr (mem_image_of_mem _ hi)
  have hg : Set.InjOn (f ∘ p) ↑(ends ∪ interior) := by
    intro i hi j hj h
    exact card_image_iff.mp hc hi hj (hf.inj (bound i hi) (bound j hj) h)
  have eq : C = (indexed G).image (Finset.image f) := by
    rw [hf.eq]
    ext e
    simp [indexed,put,List.toFinset_map]
  have he : (edges k p).image (Finset.image f) = edges k (f ∘ p) := by
    simp only [edges,image_image,Function.comp_def]
  have hb : edges k (f ∘ p) ⊆ C := by
    rw [eq,← he]
    exact Finset.image_mono _ hs
  have hz : contacts C k (f ∘ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,x⟩ hm
    obtain ⟨hem,hx⟩ := mem_sigma.mp hm
    obtain ⟨hem,hout⟩ := mem_sdiff.mp hem
    rw [eq] at hem
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hem
    have hn : u ∉ edges k p := fun h => hout (he ▸ mem_image_of_mem _ h)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨j,hj,hji⟩ := mem_image.mp (mem_inter.mp hx).2
    have hi17 : i ∈ range 17 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact mem_range.mpr (within hf.small hr (List.mem_toFinset.mp hi))
    have hpi : p j = i := hf.inj (bound j (mem_union_right _ hj)) hi17 hji
    exact disjoint_left.mp hd (mem_verts_of_mem (mem_sdiff.mpr ⟨hu,hn⟩) hi)
      (hpi ▸ mem_image_of_mem p hj)
  refine ⟨(edges k (f ∘ p),inside (f ∘ p)),⟨hb.trans sub,hb,k,f ∘ p,hg,rfl,rfl⟩,?_,?_⟩
  · change 2 - (contacts C k (f ∘ p)).card = 2
    rw [hz,card_empty,Nat.sub_zero]
  simp only [inside,image_image,Function.comp_def]

end Check17

/-- The ten charts, including the four raised ones, all contain two intact
blocks with disjoint interiors. -/
theorem seventeen_score (a : Admissible C) (c : Connected C) (sub : C ⊆ O)
    (b : slack C = 0) (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7)
    {P : Finset (Occ ℝ)} (hp : Maximizing O C P) : 4 ≤ amount C P := by
  obtain ⟨G,hG,mo⟩ := Check17.listed a c b n m t
  obtain ⟨h17,k,p,l,q,hk,hl,hd⟩ := Check17.rows hG
  obtain ⟨f,hf⟩ := mo.chart h17 n.ge
  obtain ⟨u,hu,su,eu⟩ := Check17.transport hk hf sub
  obtain ⟨v,hv,sv,ev⟩ := Check17.transport hl hf sub
  have hdis : Disjoint u.2 v.2 := by
    rw [eu,ev]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hji⟩ := mem_image.mp hy
    have hi' := hk.1 ((Finset.image_mono _ (subset_union_right (s₁ := ends) (s₂ := interior))) hi)
    have hj' := hl.1 ((Finset.image_mono _ (subset_union_right (s₁ := ends) (s₂ := interior))) hj)
    exact disjoint_left.mp hd hi ((hf.inj hj' hi' hji) ▸ hj)
  have hne : u ≠ v := by
    intro h
    obtain ⟨x,hx⟩ := hu.nonempty
    exact disjoint_left.mp hdis hx (h ▸ hx)
  have fam : Family O C {u,v} := by
    constructor
    · simp [hu,hv]
    intro x hx y hy hn
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hn rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hn rfl).elim
  have := hp.2.2 _ fam
  simpa [amount,total,hne,su,sv] using this

theorem seventeen_core (a : Admissible C) (c : Connected C) (r : Critical C)
    (sub : C ⊆ O) (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7) :
    Core unitCost O C := by
  intro P hp
  have b : slack C = 0 := by unfold slack; omega
  have h4 := seventeen_score a c sub b n m t hp
  refine ⟨Or.inl ?_,?_⟩
  · unfold excess
    rw [ordinary_value]
    omega
  intro _ u hu
  exact (tight_score a.ha a.hs r (by omega) (hp.1.1 u hu) (hp.2.1 u hu)).1


/-- Up to eighteen vertices only the order-fifteen row with slack one
still needs a separate argument. -/
theorem next_core_except (a : Admissible C) (c : Connected C) (r : Critical C)
    (sub : C ⊆ O) (hn : (verts C).card ≤ 18)
    (except : (verts C).card = 15 → C.card = 11 → tau C = 6 → Core unitCost O C) :
    Core unitCost O C := by
  by_cases hv : value unitCost C ≤ 1
  · intro P hp
    unfold excess
    refine ⟨Or.inl (by omega),?_⟩
    intro he u hu
    have hpos := hp.2.1 u hu
    have hle := valid_score_le hp (hp.1.1 u hu)
    omega
  by_cases h14 : (verts C).card ≤ 14
  · exact small_core a c r sub h14
  have ht := sparse_inequality a.ha a.hs
  have hm := sparse_count a.ha a.hs c.1
  have h2 := r.twice_tau a.ha.edges_nonempty c
  rw [ordinary_value] at hv
  have ub : tau C ≤ 7 := by omega
  have cases : ((verts C).card = 15 ∧ C.card = 11 ∧ tau C = 6) ∨
      ((verts C).card = 17 ∧ C.card = 13 ∧ tau C = 7) := by
    interval_cases tau C <;> omega
  rcases cases with ⟨n,m,t⟩|⟨n,m,t⟩
  · exact except n m t
  exact seventeen_core a c r sub n m t

#print axioms seventeen_score
#print axioms seventeen_core
#print axioms next_core_except
end JSP621

namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
open PA757.Review.Tables
variable {O C A B H R L : System ℝ} {e I : Finset ℝ} {d : ℝ → ℕ} {i j p q : ℝ}

private theorem small_atom {p : ℝ} (a : Admissible C) (c : Connected C)
    (b : slack C = 0) (n : (verts C).card = 10)
    (hp : p ∈ verts C) (bad : ∃ x ∈ verts C, Incomp C p x) :
    ∃ u : Occ ℝ, Valid C C u ∧ score C u.1 u.2 = 2 ∧ p ∉ u.2 ∧
      (∀ x, Incomp C p x → x ∉ u.2) ∧
      ∀ y ∈ u.2, ∀ z ∈ verts C, CanPrescribe C {y,z} := by
  have r : Critical C := fun e he =>
    proper_drop a.ha a.hs (by omega) (erase_ssubset he)
  obtain ⟨x,hx,bad⟩ := bad
  have leaf : ∃ x, deg C x = 1 := by
    by_contra! h
    have both := tight_pairs a.ha a.hs (by unfold slack at b; omega)
      (fun z hz => by have := one_le_deg hz; have := h z; omega) r
    obtain ⟨T,ht,hs⟩ := both p hp x hx
    exact bad T ht ⟨hs (by simp),hs (by simp)⟩
  obtain ⟨u,hu,hs⟩ := ten_leaf_score a c (Subset.refl _) b n leaf
  have ok : ∀ y ∈ u.2, ∀ z ∈ verts C, CanPrescribe C {y,z} := by
    obtain ⟨_,hb,k,g,hg,he,hi⟩ := hu
    rw [he] at hb
    rw [he,hi] at hs
    change 2 - (contacts C k g).card = 2 at hs
    have dt := Block.drop r a.ha.edges_nonempty hg hb (by omega)
    have sub := del_subset C (inside g)
    have hd := sparse_inequality (a.ha.mono sub) (sparse_subset a.hs sub)
    have hn := card_verts_eq_del (interior_support hb)
    have h7 : (inside g).card = 7 := by
      unfold inside
      rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
      decide
    have hgone : edges k g ⊆ C \ del C (inside g) := gone hb (Subset.refl _)
    have h6 : (edges k g).card = 6 := by
      unfold edges
      rw [card_image_of_injOn (labels_inj hg k)]
      exact (incidence k).1
    have hcard := card_le_card hgone
    have ce := card_sdiff_add_card_eq_card sub
    unfold slack at b
    have av : ∀ z ∈ verts C \ inside g, Available (del C (inside g)) z := by
      intro z hz
      apply PA757.Review.available (a.ha.mono sub) (sparse_subset a.hs sub) (by unfold slack; omega)
      by_contra h
      have hm : z ∈ isolates C (inside g) := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,h⟩,(mem_sdiff.mp hz).2⟩
      have := card_pos.mpr ⟨z,hm⟩
      omega
    rw [hi]
    exact fun _ hy _ hz => intact_pair a.ha.edges_nonempty r hg hb (by omega) av hy hz
  refine ⟨u,hu,hs,?_,?_,ok⟩
  · intro h
    obtain ⟨T,ht,hT⟩ := ok p h x hx
    exact bad T ht ⟨hT (by simp),hT (by simp)⟩
  intro z hz h
  obtain ⟨T,ht,hT⟩ := ok z h p hp
  exact hz T ht ⟨hT (by simp),hT (by simp)⟩

private theorem divided_tight (s : Psi.Shed H R e I d)
    (a : Admissible H) (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (g : Psi.Change R L I i j p q d) :
    Admissible L ∧ slack L = 0 ∧ (verts L).card = 13 ∧
    ∃ A B, Psi.Divided R L A B I i j p q d := by
  have aR := a.sub s.small
  have aL : Admissible L := by
    refine ⟨g.allowed.inA,?_,?_⟩
    · rw [g.eq]
      exact sparse_fresh (sparse_subset aR.hs (erase_subset _ _)) g.off (by simp)
        (g.allowed.inA.1.card3 _ g.edge)
    rw [g.eq]
    exact noQ8_fresh (aR.sub (erase_subset _ _)).hq g.off (by simp)
  have nL : (verts L).card = 13 := by
    rw [g.verts_eq,card_insert_of_notMem g.fresh]
    have := s.vertices
    omega
  have b : slack L = 0 := by
    unfold slack
    rw [g.card,g.tau_eq]
    have := s.size
    have := s.drop
    omega
  refine ⟨aL,b,nL,g.parts ?_ s.four⟩
  intro c
  have row := (all_tight 13 L aL c b nL.le).1
  unfold Num.tightRows at row
  omega


private theorem restore_atom (s : Psi.Shed H R e I d) (sub : H ⊆ O)
    (g : Psi.Change R L I i j p q d) (hc : C ∈ comps L)
    {u : Occ ℝ} (hu : Valid C C u) (hs : score C u.1 u.2 = 2)
    (hp : p ∉ u.2) (hq : q ∉ u.2) (hi : ∀ x ∈ I, x ∉ u.2) :
    Valid O H u ∧ score H u.1 u.2 = 2 := by
  have closed := isClosedIn_of_mem_comps hc
  have hi' := hi i g.left
  have hj' := hi j g.right
  have hm : ∀ v ∈ u.1, (v ∩ u.2).Nonempty := by
    obtain ⟨_,_,k,f,_,he,hf⟩ := hu
    rw [he,hf]
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx⟩ := (edge_table k).1 a ha
    exact ⟨f x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      mem_image_of_mem _ (mem_inter.mp hx).2⟩⟩
  have sb : u.1 ⊆ R := by
    intro v hv
    apply mem_of_mem_erase (g.fromR (closed.1 (hu.2.1 hv)) ?_)
    intro he
    obtain ⟨z,hz⟩ := hm v hv
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    simp only [he,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> contradiction
  refine ⟨⟨sb.trans (s.small.trans sub),sb.trans s.small,hu.2.2⟩,?_⟩
  have h0 : positions (C \ u.1) u.2 = ∅ := by
    unfold score at hs
    exact card_eq_zero.mp (by omega)
  have hz : positions (H \ u.1) u.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨v,x⟩ h
    obtain ⟨hv,hx⟩ := mem_sigma.mp h
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have hxC := hu.support hx'
    have hxL := verts_mono closed.1 hxC
    rw [g.verts_eq,mem_insert] at hxL
    have hxR := hxL.resolve_left (fun h => hq (h ▸ hx'))
    have hvR : v ∈ R := by
      by_contra h
      apply hi x _ hx'
      apply s.pos
      rw [s.marked,remark_apply hxR,Pi.zero_apply,zero_add]
      exact one_le_deg (mem_verts_of_mem (mem_sdiff.mpr ⟨hv,h⟩) hx)
    have ne : v ≠ {i,j,p} := by
      intro eq
      simp only [eq,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> contradiction
    have hvC := closed.2 v (g.survives hvR ne) (not_disjoint_iff.mpr ⟨x,hx,hxC⟩)
    exact notMem_empty (⟨v,x⟩ : Position ℝ)
      (h0 ▸ (show (⟨v,x⟩ : Position ℝ) ∈ positions (C \ u.1) u.2 from
        mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hvC,hn⟩,mem_inter.mpr ⟨hx,hx'⟩⟩))
  simp [score,hz]

open PA757.Review.Psi in
theorem adjacent_score (s : Shed H R e I d) (a : Admissible H) (sub : H ⊆ O)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (hi : i ∈ I) (hj : j ∈ I) (old : ({i,j,p}:link) ∈ R) :
    ∃ u : Occ ℝ, Valid O H u ∧ score H u.1 u.2 = 2 := by
  obtain ⟨q,L,g⟩ := s.toColdSet.replace hi hj old
  obtain ⟨aL,bL,nL,A,B,h⟩ := divided_tight s a n m t g
  have aA := aL.sub (isClosedIn_of_mem_comps h.hd).1
  have aB := aL.sub (isClosedIn_of_mem_comps h.hb).1
  have bA := component_tight aL bL h.hd
  have bB := component_tight aL bL h.hb
  have cA := connected_component aL.ha h.hd
  have cB := connected_component aL.ha h.hb
  have prior : Prior 20 := no_challenge.outer Tables.local_checked
  have lm : R.card < 20 := by have := s.size; omega
  have price : Psi.cost L (PA757.Four.pins (insert p I)) ≤ 204 := by
    have := g.cost_bound
    have := s.four
    have hh := s.bill
    rw [val_eq] at hh
    omega
  by_cases nA : (verts A).card = 10
  · obtain ⟨u,hu,hs,hq,miss,_⟩ := small_atom aA cA bA nA h.inq
      ⟨i,h.iq,h.no_both_d prior lm price hi⟩
    exact ⟨u,restore_atom s sub g h.hd hu hs
      (fun hx => disjoint_left.mp h.disjoint (hu.support hx) h.inp)
      hq (fun _ hx => miss _ (h.no_both_d prior lm price hx))⟩
  have nB : (verts B).card = 10 := by
    have ra := (all_tight _ A aA cA bA le_rfl).1
    have rb := (all_tight _ B aB cB bB le_rfl).1
    have := sum_card_verts_comps aL.ha.edges_nonempty
    rw [h.pair,sum_pair h.distinct] at this
    unfold Num.tightRows at ra rb
    omega
  obtain ⟨x,hx,hxB⟩ := h.other
  obtain ⟨u,hu,hs,hp,miss,_⟩ := small_atom aB cB bB nB h.inp
    ⟨x,hxB,h.no_both_b prior lm price hx⟩
  exact ⟨u,restore_atom s sub g h.hb hu hs hp
    (fun hx => disjoint_left.mp h.disjoint h.inq (hu.support hx))
    (fun _ hx => miss _ (h.no_both_b prior lm price hx))⟩

#print axioms adjacent_score
end JSP621

namespace JSP621.Check15
open E757 PA757 PA757.Review PA757.Review.Psi Erdos757EightFifteenths Finset
open PA757.Review.Tables PA757.Four
variable {H R F K T D A B : System ℝ} {I e : link} {b d : ℝ → ℕ}
  {p q r w x y z : ℝ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem octet_cert : ∀ s ∈ small8, ∀ i ∈ range s.n, ∀ j ∈ range s.n, ∀ k ∈ range s.n,
    entry s.w i &&& entry s.w j = 0 → entry s.w i &&& entry s.w k = 0 →
    entry s.w j &&& entry s.w k = 0 → False := by decide +kernel

private theorem octet_triangle (a : Admissible F) (al : Allowed F) (c : Connected F)
    (v : Psi.Vector F 8 5 3) (h : TriangleMarks F b) : False := by
  have cf := cut_free a.ha a.hs (by unfold slack; rw [v.verts,v.edges,v.cover]; decide) c
  obtain ⟨s,hs,_,f,k⟩ := reading_of v eight_test (Octet.proved ⟨al,cf,v⟩)
  obtain ⟨p,hp,q,hq,r,hr,_,_,_,pq,pr,qr⟩ := h
  obtain ⟨i,hi,rfl⟩ := k.c.point (mem_anchors.mp hp).1
  obtain ⟨j,hj,rfl⟩ := k.c.point (mem_anchors.mp hq).1
  obtain ⟨l,hl,rfl⟩ := k.c.point (mem_anchors.mp hr).1
  exact octet_cert s hs i (mem_range.mpr hi) j (mem_range.mpr hj) l (mem_range.mpr hl)
    (book.off k.b k.c k.t hi hj pq) (book.off k.b k.c k.t hi hl pr)
    (book.off k.b k.c k.t hj hl qr)

/-- The three remaining marks cannot all be leaves. The residual octet
would have three pairwise incompatible vertices. -/
private theorem star_impossible (a : Admissible R)
    (n : (verts R).card = 12) (m : R.card = 8) (t : tau R = 4)
    (s : OldStar R F I b w x p y q z r) : False := by
  have aF := a.sub s.strict.1
  have dt := tau_le_tau_del_add_one a.ha.edges_nonempty w
  rw [← s.residual] at dt
  have := s.size
  have := card_le_card s.removed
  have := s.card4
  have := card_sdiff_add_card_eq_card (verts_mono s.strict.1)
  have := sparse_inequality aF.ha aF.hs
  have v : Psi.Vector F 8 5 3 := ⟨by omega,by omega,by omega⟩
  have hd : tau R = tau F + 1 := by omega
  obtain ⟨pq,pr,qr⟩ := triple_ne s.allowed.inA.1 s.survives
  refine octet_triangle aF s.allowed s.connected v (b := remark R F b)
    ⟨p,s.partners (by simp),q,s.partners (by simp),r,s.partners (by simp),pq,pr,qr,?_,?_,?_⟩
  · apply s.incomp hd (show z ∈ I by rw [s.old]; simp)
    intro e he
    rcases s.lost he with rfl|rfl|rfl <;> simp
  · apply s.incomp hd (show y ∈ I by rw [s.old]; simp)
    intro e he
    rcases s.lost he with rfl|rfl|rfl <;> simp
  apply s.incomp hd (show x ∈ I by rw [s.old]; simp)
  intro e he
  rcases s.lost he with rfl|rfl|rfl <;> simp

/-- A disconnected 11,6,4 critical residue has an octet as one of its sides. -/
private theorem octet_side (a : Admissible T)
    (n : (verts T).card = 11) (m : T.card = 6) (t : tau T = 4)
    (eq : comps T = {A,B}) (ne : A ≠ B) : Psi.Vector A 8 5 3 ∨ Psi.Vector B 8 5 3 := by
  have ha : A ∈ comps T := by rw [eq]; simp
  have hb : B ∈ comps T := by rw [eq]; simp
  have r : Critical T := fun e he =>
    proper_drop a.ha a.hs (by unfold slack; omega) (erase_ssubset he)
  have side : ∀ C ∈ comps T, 2 * tau C ≤ C.card + 1 ∧
      11 * tau C ≤ 3 * (verts C).card + 2 * C.card ∧ 1 ≤ C.card := by
    intro C hc
    have ac := a.sub (isClosedIn_of_mem_comps hc).1
    exact ⟨(r.component a.ha.edges_nonempty hc).twice_tau ac.ha.edges_nonempty
      (connected_component a.ha hc),sparse_inequality ac.ha ac.hs,
      (nonempty_of_mem_comps hc).card_pos⟩
  have h1 := sum_card_verts_comps a.ha.edges_nonempty
  have h2 := sum_card_comps a.ha.edges_nonempty
  have h3 := tau_eq_sum_comps a.ha.edges_nonempty
  rw [eq,sum_pair ne] at h1 h2 h3
  have := side A ha
  have := side B hb
  have bound : tau A ≤ 3 := by omega
  have h : tau A = 3 ∨ tau B = 3 := by
    have hb : tau B ≤ 3 := by omega
    interval_cases tau A <;> interval_cases tau B <;> omega
  rcases h with h|h
  · exact Or.inl ⟨by omega,by omega,h⟩
  exact Or.inr ⟨by omega,by omega,h⟩


/- Construct the same three demands as Shed.post (Pan Arabica Systems,
Trio.lean). Here the exact order gives the isolate and cost bounds. -/
private theorem double_mark (a : Admissible H) (s : Shed H R e I d)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (g : Marks R I) (h3 : I.card = 3) (eq : I = {x,y,z}) (dx : deg R x = 2)
    (aim : Aim R x y z) : False := by
  let T := del R {x}
  let O : link := {y,z}
  let D := insert O (linkDemands R T)
  let b := remark R T (pins I)
  have hx : x ∈ I := by rw [eq]; simp
  have xy : x ≠ y := by intro h; rw [eq,h] at h3; simp at h3; grind
  have xz : x ≠ z := by intro h; rw [eq,h,Finset.insert_comm z y] at h3; simp at h3; grind
  have yz : y ≠ z := by intro h; rw [eq,h] at h3; simp at h3; grind
  have oi : O ⊆ I := by rw [eq]; exact Finset.subset_insert _ _
  have ne : ∀ w ∈ O, x ≠ w := by simp [O,xy,xz]
  have aT := a.sub ((del_subset R {x}).trans s.small)
  obtain ⟨tc,mc,nc,_,_⟩ := s.deletion hx dx h3
  have nt : T.card = 6 := by unfold T; omega
  have tt : tau T = 4 := by unfold T; omega
  have ns := sparse_inequality aT.ha aT.hs
  have iso : (isolates R {x}).card = 0 := by omega
  have vt : (verts T).card = 11 := by unfold T; omega
  have os : O ⊆ verts T := fun w hw => survives_delete (s.sub (oi hw)) (ne _ hw) iso
  have sb : T ⊆ R := del_subset _ _
  have sep : ∀ P ∈ linkDemands R T, Disjoint O P := by
    rintro P hP
    obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hP
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      g.sep _ hx _ (oi hw) (ne _ hw) (adj_iff_incident.mpr
        ⟨ne _ hw,f,(Finset.mem_sdiff.mp hf).1,single_lost_mem hf,(Finset.mem_inter.mp hw').1⟩)
  obtain ⟨P,Q,pq,hp,hq,dis⟩ := degree_two_links s.a.inA (s.sub hx) dx iso
  change linkDemands R T = _ at pq
  have hh := triple_dis (Finset.card_pair yz) hp hq (sep P (by rw [pq];simp))
    (sep Q (by rw [pq];simp)) dis
  have hd : D = {O,P,Q} := by unfold D; rw [pq]
  have ht : tau T = tau R := tau_del_of_forced s.a.inA.edges_nonempty
    (fun U hu h => s.cold x hx ⟨U,hu,h⟩)
  have tr : Trio T D b := by
    refine ⟨s.a.mono sb,s.light_marks.1.remark sb,s.light_marks.2.remarkable s.a sb,
      link_extra_marks R os (fun _ h => pins_pos.mpr (oi h)),hd.symm ▸ hh.1,hd.symm ▸ hh.2.1,
      hd.symm ▸ hh.2.2,?_,no_lift_unavailable ht (fun w h => s.cold w (oi h)),
      s.triple_size h3 hx dx iso⟩
    intro a ha h2 p hp q hq adj
    rcases Finset.mem_insert.mp ha with rfl|ha
    · obtain ⟨pn,t,ht,hpt,hqt⟩ := adj_iff_incident.mp adj
      exact g.sep p (oi hp) q (oi hq) pn (adj_iff_incident.mpr ⟨pn,t,sb ht,hpt,hqt⟩)
    exact linkDemands_nonadj s.a.inA sb ha hp hq adj

  rcases s.through eq dx aim iso h3 with c|⟨A,B,hab,diff,hit⟩
  · have r : Critical T := fun e he =>
      proper_drop aT.ha aT.hs (by unfold slack; omega) (erase_ssubset he)
    have := r.twice_tau aT.ha.edges_nonempty c
    omega
  have prior : Prior 20 := no_challenge.outer Tables.local_checked
  have price : Psi.cost T b ≤ 249 := by
    unfold Psi.cost
    rw [tr.w,nt,tt,vt]
    omega
  have ha : A ∈ comps T := by unfold T; rw [hab]; simp
  have hb : B ∈ comps T := by unfold T; rw [hab]; simp
  rcases octet_side aT vt nt tt hab diff with va|vb
  · exact octet_triangle (aT.sub (isClosedIn_of_mem_comps ha).1) (tr.a.component ha)
      (connected_component aT.ha ha) va (tr.side prior (by omega) price ha hb diff hit)
  exact octet_triangle (aT.sub (isClosedIn_of_mem_comps hb).1) (tr.a.component hb)
    (connected_component aT.ha hb) vb
    (tr.side prior (by omega) price hb ha diff.symm (fun e he => (hit e he).symm))

theorem shed_score (a : Admissible H) (s : Shed H R e I d) {O : sys} (sub : H ⊆ O)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6) :
    ∃ u : Score.Occ ℝ, Score.Valid O H u ∧ Packing.score H u.1 u.2 = 2 := by
  have prior : Prior 20 := no_challenge.outer Tables.local_checked
  have := s.size
  have := s.vertices
  have := s.drop
  have price : Psi.cost R d ≤ 605 := by
    have h := s.bill
    rw [val_eq] at h
    omega
  by_cases ex : ∃ i ∈ I, ∃ j ∈ I, ∃ p, ({i,j,p}:link) ∈ R
  · obtain ⟨i,hi,j,hj,p,old⟩ := ex
    exact adjacent_score s a sub n m t hi hj old
  have g : Marks R I := by
    refine ⟨s.a.inA.1,s.a.subcubic,s.low,?_⟩
    intro i hi j hj ij hadj
    obtain ⟨_,f,hf,hif,hjf⟩ := adj_iff_incident.mp hadj
    obtain ⟨p,-,-,rfl⟩ := exists_third s.a.inA.1 hf hif hjf ij
    exact ex ⟨i,hi,j,hj,p,hf⟩
  exfalso
  have h3 : I.card = 3 := by
    by_contra ne
    have := s.three
    have := s.four
    exact s.toColdSet.nonsep g prior (by omega) (by omega) price
  obtain ⟨u,hu,_,du⟩ := s.dup h3
  have hf := s.toColdSet.repeated prior (by omega) price g h3 hu du
  by_cases all : ∀ i ∈ I, deg R i = 1
  · obtain ⟨w,x,p,y,q,z,r,star,eq,old⟩ := inserted_side s.a all hf
    have st : OldStar R (del R {w}) I d w x p y q z r :=
      ⟨s.toColdSet,all,star,eq,old,rfl,h3⟩
    exact star_impossible (a.sub s.small) (by omega) (by omega) (by omega) st
  obtain ⟨x,y,z,eq,dx,aim⟩ := select_mark s.a s.sub g h3 hf all
  exact double_mark a s n m t g h3 eq dx aim

#print axioms shed_score
end JSP621.Check15

namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
variable {O H K A B : System ℝ} {x y : ℝ}

/-- A tight order-ten component can be charged to two links if no
positive score survives in the host and at most three incidences enter. -/
private theorem atom_two (a : Admissible A) (c : Connected A)
    (b : slack A = 0) (n : (verts A).card = 10) (s : A ⊆ H)
    (hz : ∀ u, Valid H H u → score H u.1 u.2 = 0)
    (low : (incidences H A).card ≤ 3) : Slots H A 2 := by
  have r : Critical A := fun e he =>
    proper_drop a.ha a.hs (by omega) (erase_ssubset he)
  have first := Score.one r a.ha.edges_nonempty H
  by_cases cp : Score.Compatible A
  · exact compatible_slots first cp
  unfold Score.Compatible at cp
  push Not at cp
  obtain ⟨x,hx,y,hy,fail⟩ := cp
  have hi : Incomp A x y := fun T ht hm =>
    fail ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  obtain ⟨u,hu,hs,_,_,pres⟩ := small_atom a c b n hx ⟨y,hy,hi⟩
  have hv := hz u ⟨hu.1.trans s,hu.2.1.trans s,hu.2.2⟩
  have hm := positions_add s hu.2.1 u.2
  have hh : positions (H \ A) u.2 ⊆ incidences H A := positions_subset _ hu.support
  have := card_sdiff_add_card_eq_card hh
  unfold score at hs hv
  apply two_of_almost first (A := positions (H \ A) u.2) (by omega)
  exact fun p hp _ hy => pres _ (mem_inter.mp (mem_sigma.mp hp).2).2 _ hy

private theorem tight_thirteen (a : Admissible H) (co : Connected H) (cr : Critical H)
    (hz : ∀ u, Valid H H u → score H u.1 u.2 = 0)
    (sub : K ⊂ H) (kn : (verts K).card = 13) (km : K.card = 8) (kt : tau K = 5)
    (hm : H.card = 11) (low : (incidences H K).card ≤ 5) : False := by
  have ak := a.sub sub.1
  have b : slack K = 0 := by unfold slack; omega
  have r : Critical K := fun e he =>
    proper_drop ak.ha ak.hs (by omega) (erase_ssubset he)
  have hne := ak.ha.edges_nonempty
  have cnt := cr.piece_count a.ha.edges_nonempty co sub r
  have more := one_le_ncomp hne (card_pos.mp (show 0 < K.card by omega))
  have nc : ncomp K ≠ 1 := fun h => by
    have := r.twice_tau hne (connected_of_ncomp ak.ha h)
    omega
  rw [ncomp_eq_card_comps] at more nc
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp (show (comps K).card = 2 by omega)
  have ha : A ∈ comps K := by rw [eq]; simp
  have hb : B ∈ comps K := by rw [eq]; simp
  have count := positions_bound H K
  rw [eq,sum_pair ne] at count
  have sides : ∀ C ∈ comps K, Slots H C 1 ∧ 1 < (incidences H C).card := by
    intro C hc
    have ss := (isClosedIn_of_mem_comps hc).1
    have one := Score.one (r.component hne hc) (ak.ha.mono ss).edges_nonempty H
    exact ⟨one,one.strict co a.ha.edges_nonempty cr
      (lt_of_le_of_lt ss sub) (nonempty_of_mem_comps hc)⟩
  have hA := sides A ha
  have hB := sides B hb
  have ten : ∃ C ∈ comps K, (verts C).card = 10 ∧ (incidences H C).card ≤ 3 := by
    have row := fun C (hc : C ∈ comps K) => (all_tight _ C
      (ak.sub (isClosedIn_of_mem_comps hc).1) (connected_component ak.ha hc)
      (component_tight ak b hc) le_rfl).1
    have ra := row A ha
    have rb := row B hb
    have := sum_card_verts_comps hne
    rw [eq,sum_pair ne] at this
    unfold Num.tightRows at ra rb
    by_cases h : (verts A).card = 10
    · exact ⟨A,ha,h,by omega⟩
    exact ⟨B,hb,by omega,by omega⟩
  obtain ⟨C,hc,v,hsmall⟩ := ten
  have cs := (isClosedIn_of_mem_comps hc).1
  have cap := atom_two (ak.sub cs) (connected_component ak.ha hc) (component_tight ak b hc)
    v (cs.trans sub.1) hz hsmall
  let w : System ℝ → ℕ := fun D => if D = C then 2 else 1
  have hcap : ∀ D ∈ comps K, HasCapacity H D (w D) := by
    intro D hd
    unfold w
    split
    next h => exact h.symm ▸ cap.capacity
    exact (sides D hd).1.capacity
  have hmatch := strict_matching co a.ha.edges_nonempty cr (comps K) w (card_pos.mp more)
    (fun D hD => ⟨nonempty_of_mem_comps hD,lt_of_le_of_lt (isClosedIn_of_mem_comps hD).1 sub⟩)
    (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn) hcap
  have hbound := hmatch.trans_le (card_le_card (surviving_links H K))
  rw [eq,sum_pair ne,card_sdiff_of_subset sub.1] at hbound
  rw [eq,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl <;> simp [w,ne,ne.symm,hm,km] at hbound

private theorem fifteen_incomp (a : Admissible H) (co : Connected H) (cr : Critical H)
    (hz : ∀ u, Valid H H u → score H u.1 u.2 = 0)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y) (inc : Incomp H x y) :
    deg H x + deg H y ≤ 3 := by
  by_contra! high
  have sv := insert_subset hx (singleton_subset_iff.mpr hy)
  have s := del_ssubset sv (insert_nonempty _ _)
  have k := a.sub s.1
  have := sparse_inequality k.ha k.hs
  have := incomp_del_le a.ha ne inc
  have := common_edge_budget a.ha ne
  have := card_sdiff_add_card_eq_card s.1
  have hv := card_verts_eq_del sv
  rw [card_pair ne] at hv
  have hd := sum_le_sum_of_subset (f := deg H) (removed_subset sv)
  rw [sum_pair ne] at hd
  have := lost_budget a.ha s.1
  exact tight_thirteen a co cr hz s (by omega) (by omega) (by omega) m (by omega)

end JSP621

namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
variable {O H : System ℝ}

/-- Slack one also rules out defective blocks: losing a seventh edge
would already spend two more units in the eleven-fold inequality. -/
theorem one_slack_intact (a : Admissible H) (r : Critical H)
    (small : slack H ≤ 1) {u : Occ ℝ} (hv : Valid O H u) (hpos : 0 < score H u.1 u.2) :
    score H u.1 u.2 = 2 := by
  obtain ⟨_,hb,k,g,hg,he,hi⟩ := hv
  rw [he] at hb
  rw [he,hi] at hpos ⊢
  change 0 < 2 - (contacts H k g).card at hpos
  have dt := Block.drop r a.ha.edges_nonempty hg hb (by omega)
  have sub := del_subset H (inside g)
  have hd := sparse_inequality (a.ha.mono sub) (sparse_subset a.hs sub)
  have hn := card_verts_eq_del (interior_support hb)
  have h7 : (inside g).card = 7 := by
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have hgone : edges k g ⊆ H \ del H (inside g) := gone hb (Subset.refl _)
  have h6 : (edges k g).card = 6 := by
    unfold edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have ce := card_sdiff_add_card_eq_card sub
  unfold slack at small
  have heq : edges k g = H \ del H (inside g) := eq_of_subset_of_card_le hgone (by omega)
  have hz : contacts H k g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,x⟩ hm
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    apply hn
    rw [heq]
    exact mem_sdiff.mpr ⟨he,fun h => disjoint_left.mp (mem_filter.mp h).2
      (mem_inter.mp hx).1 (mem_inter.mp hx).2⟩
  change 2 - (contacts H k g).card = 2
  rw [hz,card_empty,Nat.sub_zero]

theorem fifteen_except_high (a : Admissible H) (co : Connected H) (r : Critical H)
    (sub : H ⊆ O) (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (high : ¬ Subcubic H → ∃ u : Occ ℝ, Valid O H u ∧ score H u.1 u.2 = 2) :
    Score.Core unitCost O H := by
  intro P hp
  have b : slack H = 1 := by unfold slack; omega
  have val : value unitCost H = 2 := by rw [ordinary_value]; omega
  have rigid : ∀ u ∈ P, score H u.1 u.2 = 2 :=
    fun u hu => one_slack_intact a r b.le (hp.1.1 u hu) (hp.2.1 u hu)
  refine ⟨?_,fun _ => rigid⟩
  by_cases amt : 2 ≤ amount H P
  · exact Or.inl (by unfold excess; omega)
  have hzO : ∀ u, Valid O H u → score H u.1 u.2 = 0 := by
    intro u hu
    by_contra! h
    have := one_slack_intact a r b.le hu (by omega)
    have := valid_score_le hp hu
    omega
  have hz : ∀ u, Valid H H u → score H u.1 u.2 = 0 :=
    fun u hu => hzO u ⟨hu.1.trans sub,hu.2⟩
  have ham : amount H P = 0 := by
    apply sum_eq_zero
    exact fun u hu => hzO u (hp.1.1 u hu)
  refine Or.inr ⟨val,ham,?_⟩
  have subc : Subcubic H := by
    by_contra h
    obtain ⟨u,hu,h2⟩ := high h
    exact absurd (hzO _ hu) (by omega)
  have leaf : ∀ x ∈ verts H, 2 ≤ deg H x := by
    intro x hx
    by_contra! low
    have dx : deg H x = 1 := by have := one_le_deg hx; omega
    obtain ⟨y,z,he,xy,xz,_⟩ := Psi.leaf_triple a.ha dx
    have c := cut_free a.ha a.hs b.le co
    have side : ∀ y' ∈ ({x,y,z}:link), x ≠ y' → deg H y' = 2 := by
      intro u hu ne
      have := corner_lower a c (by omega) dx he (by simp) hu ne
      have := fifteen_incomp a co r hz n m t hx (mem_verts_of_mem he hu) ne
        (leaf_incomp dx he (by simp) hu ne)
      omega
    have prior : Psi.Prior 20 := no_challenge.outer Tables.local_checked
    have al := Allowed.of_connected a.ha subc (noncubic_of_sparse a.ha a.hs co.1) co
    have cost : Psi.val H ≤ 107 := by rw [Psi.val_eq]; omega
    obtain ⟨R,I,d,s⟩ := (prior.light Tables.ten_leaf 20).support prior al c
      (by omega) (by omega) cost he dx (side y (by simp) xy) (side z (by simp) xz)
    obtain ⟨u,hu,h2⟩ := Check15.shed_score a s sub n m t
    have := hzO _ hu
    omega
  intro x hx y hy
  by_cases ne : x = y
  · subst y
    obtain ⟨T,ht,hm⟩ := r.available a.ha.edges_nonempty hx
    exact ⟨T,ht,by simpa using hm⟩
  by_contra neg
  have inc : Incomp H x y := fun T ht hm =>
    neg ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have := fifteen_incomp a co r hz n m t hx hy ne inc
  have := leaf x hx
  have := leaf y hy
  omega

theorem next_subcubic (a : Admissible H) (co : Connected H) (r : Critical H)
    (sub : H ⊆ O) (hn : (verts H).card ≤ 18) (d : Subcubic H) : Score.Core unitCost O H :=
  next_core_except a co r sub hn (fun n m t =>
    fifteen_except_high a co r sub n m t (fun h => (h d).elim))

#print axioms fifteen_except_high
#print axioms next_subcubic
end JSP621

namespace JSP621.Check15
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
variable {H O A B K J F D : sys} {p q x : ℝ}

private theorem separate (a : Admissible K) (n : (verts K).card = 9)
    (m : K.card = 6) (t : tau K = 3) (ip : ¬ Available K p) (iq : ¬ Available K q) :
    ¬ (adjGraph K).Adj p q := by
  intro had
  obtain ⟨ne,e,he,hp,hq⟩ := adj_iff_incident.mp had
  have sub := erase_subset e K
  have c := a.sub sub
  have dt := tau_del_of_forced a.ha.edges_nonempty (y := p)
    (fun T hT hx => ip ⟨T,hT,hx⟩)
  have sd : del K {p} ⊆ K.erase e := by
    intro f hf
    exact mem_erase.mpr ⟨fun hf' => disjoint_left.mp (mem_filter.mp hf).2
      (hf'.symm ▸ hp) (mem_singleton_self _),(mem_filter.mp hf).1⟩
  have eq := le_antisymm (tau_mono a.ha.edges_nonempty sub)
    (dt ▸ tau_mono c.ha.edges_nonempty sd)
  have := card_erase_add_one he
  have := card_le_card (verts_mono sub)
  have := sparse_inequality c.ha c.hs
  have small : slack (K.erase e) ≤ 4 := by unfold slack; omega
  have outside : ∀ z ∈ e, ¬ Available K z → z ∉ verts (K.erase e) := by
    intro z hz miss hv
    obtain ⟨T,ht,hzt⟩ := PA757.Review.available c.ha c.hs small hv
    apply miss
    refine ⟨T,⟨?_,ht.2.trans eq⟩,hzt⟩
    intro f hf
    by_cases h : f = e
    · exact ⟨z,mem_inter.mpr ⟨h.symm ▸ hz,hzt⟩⟩
    exact ht.1 _ (mem_erase.mpr ⟨h,hf⟩)
  have h : ({p,q} : link) ⊆ verts K \ verts (K.erase e) :=
    insert_subset (mem_sdiff.mpr ⟨mem_verts_of_mem he hp,outside p hp ip⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_verts_of_mem he hq,outside q hq iq⟩))
  have h1 := card_le_card h
  rw [card_pair ne,card_sdiff_of_subset (verts_mono sub)] at h1
  omega

/-- Complete the nine-point side with a leaf on the two shared vertices.
The other side is an octet, so both shared points are unavailable here. -/
theorem split_score (a : Admissible H) (co : Connected H) (sub : H ⊆ O)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (eq : K ∪ J = H) (kn : (verts K).card ≤ 9) (km : K.card ≤ 6)
    (jn : (verts J).card ≤ 8) (jm : J.card ≤ 5) :
    ∃ u : Occ ℝ, Valid O H u ∧ score H u.1 u.2 = 2 := by
  have sk : K ⊆ H := eq ▸ subset_union_left
  have sj : J ⊆ H := eq ▸ subset_union_right
  have ak := a.sub sk
  have aj := a.sub sj
  have tk := sparse_inequality ak.ha ak.hs
  have tj := sparse_inequality aj.ha aj.hs
  have ht := tau_union_le ak.ha aj.ha
  rw [eq] at ht
  have dis : Disjoint K J := by
    have := card_union_add_card_inter K J
    rw [eq] at this
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have cm := card_union_of_disjoint dis
  rw [eq] at cm
  have overlap := (cut_free a.ha a.hs (by unfold slack; omega) co).2 K J
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) dis eq
  have v := card_union_add_card_inter (verts K) (verts J)
  rw [← verts_union,eq] at v
  obtain ⟨p,q,ne,hpq⟩ := card_eq_two.mp (show (verts K ∩ verts J).card = 2 by omega)
  have miss : ∀ y ∈ ({p,q}:link), y ∈ verts K ∧ ¬ Available K y := by
    intro y hy
    obtain ⟨hy,hj⟩ := mem_inter.mp (hpq.symm ▸ hy : y ∈ verts K ∩ verts J)
    refine ⟨hy,fun av => ?_⟩
    have hh := tau_union_saving av
      (PA757.Review.available aj.ha aj.hs (by unfold slack; omega) hj)
    rw [eq] at hh
    omega
  obtain ⟨hp,ip⟩ := miss p (by simp)
  obtain ⟨hq,iq⟩ := miss q (by simp)
  have na := separate ak (by omega) (by omega) (by omega) ip iq
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (verts K)
  have al := ak.fresh hp hq hz ne na
  let W := insert ({p,q,z}:link) K
  have nv : (verts W).card = 10 := by
    unfold W
    rw [add_leaf_verts hp hq z,card_insert_of_notMem hz]
    omega
  have neW : ({p,q,z}:link) ∉ K := fresh_notMem hz (by simp)
  have me : W.card = 7 := by unfold W; rw [card_insert_of_notMem neW]; omega
  have tw : tau K + 1 ≤ tau W := tau_insert_fresh_ge ak.ha.edges_nonempty hz
    (fun T ht hx => ip ⟨T,ht,hx⟩) (fun T ht hx => iq ⟨T,ht,hx⟩)
  have sw : slack W = 0 := by
    have nn : 0 ≤ slack W := al.nn
    unfold slack at nn ⊢
    omega
  have cw : Connected W := by
    apply connected_of_ncomp al.ha
    have hl := one_le_ncomp al.ha.edges_nonempty (insert_nonempty _ _)
    have hu := card_add_two_ncomp_le al.ha.1.card3 al.hs
    change 1 ≤ ncomp W at hl
    change W.card + 2 * ncomp W ≤ (verts W).card at hu
    change ncomp W = 1
    omega
  have hl : deg W z = 1 := deg_fresh_leaf hz (by simp)
  have hw : ({p,q,z}:link) ∈ W := mem_insert_self _ _
  have nzp : z ≠ p := fun h => hz (h.symm ▸ hp)
  have nzq : z ≠ q := fun h => hz (h.symm ▸ hq)
  obtain ⟨u,hu,hs,hzu,ban,_⟩ := small_atom al cw sw nv
    (mem_verts_of_mem hw (show z ∈ _ by simp)) ⟨p,mem_verts_of_mem hw (by simp),
      leaf_incomp hl hw (by simp) (by simp) nzp⟩
  have hpu := ban p (leaf_incomp hl hw (by simp) (by simp) nzp)
  have hqu := ban q (leaf_incomp hl hw (by simp) (by simp) nzq)
  have hk : u.1 ⊆ K := by
    intro e he
    apply (mem_insert.mp (hu.1 he)).resolve_left
    intro h
    obtain ⟨_,_,k,g,_,hu1,hu2⟩ := hu
    rw [hu1] at he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := (edge_table k).1 r hr
    have hgi : g i ∈ ({p,q,z}:link) := h ▸ mem_image_of_mem _ (mem_inter.mp hi).1
    have hgu : g i ∈ u.2 := hu2.symm ▸ mem_image_of_mem _ (mem_inter.mp hi).2
    simp only [mem_insert,mem_singleton] at hgi
    rcases hgi with h'|h'|h' <;> rw [h'] at hgu <;> contradiction
  refine ⟨u,⟨(hk.trans sk).trans sub,hk.trans sk,hu.2.2⟩,?_⟩
  have incl : positions (H \ u.1) u.2 ⊆ positions (W \ u.1) u.2 := by
    rintro ⟨f,y⟩ h
    obtain ⟨hf,hy⟩ := mem_sigma.mp h
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨?_,hn⟩,hy⟩
    rw [← eq] at hf
    rcases mem_union.mp hf with hf|hf
    · exact mem_insert_of_mem hf
    have hiy := (mem_inter.mp hy).2
    have hyw := hu.support hiy
    rw [add_leaf_verts hp hq z,mem_insert] at hyw
    have hky := hyw.resolve_left (fun h => hzu (h ▸ hiy))
    have hy' := mem_inter.mpr ⟨hky,mem_verts_of_mem hf (mem_inter.mp hy).1⟩
    rw [hpq,mem_insert,mem_singleton] at hy'
    rcases hy' with h'|h' <;> rw [h'] at hiy <;> contradiction
  have := card_le_card incl
  change score W u.1 u.2 = 2 at hs
  unfold score at hs ⊢
  omega
end JSP621.Check15

namespace JSP621.Check15
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing
open PA757.Review.Tables
variable {H O A B C F D : sys} {p q x : ℝ} {e f g h : link}

private theorem split_high (r : Raised H F D x) (eq : touched F D = comps F)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6) :
    ∃ A B C : sys, comps F = {A,B,C} ∧ Psi.Vector A 8 5 3 ∧ B.card = 1 ∧ C.card = 1 ∧
      A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have nn := r.order
  have mm := r.count
  have tt := r.t
  have a := r.s.adm
  have hn := a.ha.edges_nonempty
  have cr : Critical F := fun e he => proper_drop a.ha a.hs r.s.small (erase_ssubset he)
  have side : ∀ J ∈ comps F, 2 * tau J ≤ J.card + 1 ∧
      11 * tau J ≤ 3 * (verts J).card + 2 * J.card ∧ 1 ≤ J.card := by
    intro J hj
    have aj := a.sub (isClosedIn_of_mem_comps hj).1
    exact ⟨(cr.component hn hj).twice_tau aj.ha.edges_nonempty (connected_component a.ha hj),
      sparse_inequality aj.ha aj.hs,(nonempty_of_mem_comps hj).card_pos⟩
  have many : ∑ J ∈ comps F, 2 * tau J ≤ ∑ J ∈ comps F, (J.card + 1) :=
    sum_le_sum fun J hj => (side J hj).1
  rw [← mul_sum,← tau_eq_sum_comps hn,sum_add_distrib,sum_card_comps hn,
    sum_const,smul_eq_mul,mul_one] at many
  have cap := r.s.size_le
  rw [eq] at cap
  obtain ⟨U,V,W,uv,uw,vw,ec⟩ := card_eq_three.mp (show (comps F).card = 3 by omega)
  have h1 := sum_card_verts_comps hn
  have h2 := sum_card_comps hn
  have h3 := tau_eq_sum_comps hn
  rw [ec,sum_tri _ uv uw vw] at h1 h2 h3
  have := side U (by rw [ec]; simp)
  have := side V (by rw [ec]; simp)
  have := side W (by rw [ec]; simp)
  have tu : tau U ≤ 3 := by omega
  have tv : tau V ≤ 3 := by omega
  have top : tau U = 3 ∨ tau V = 3 ∨ tau W = 3 := by
    have uwt : tau W ≤ 3 := by omega
    have h : ∀ J ∈ comps F, tau J = 2 → J.card = 3 → 3 * (verts J).card + 2 * J.card ≥ 11 * tau J + 2 := by
      intro J hj tj mj
      have := side J hj
      omega
    have hu := h U (by rw [ec];simp)
    have hv := h V (by rw [ec];simp)
    have hw := h W (by rw [ec];simp)
    omega
  rcases top with top|top|top
  · exact ⟨U,V,W,ec,⟨by omega,by omega,top⟩,by omega,by omega,uv,uw,vw⟩
  · exact ⟨V,U,W,ec.trans (insert_comm ..),⟨by omega,by omega,top⟩,
      by omega,by omega,uv.symm,vw,uw⟩
  exact ⟨W,U,V,by rw [ec];ext;simp;tauto,⟨by omega,by omega,top⟩,
    by omega,by omega,uw.symm,vw.symm,uv⟩

private theorem octet_read (a : Admissible A) (c : Connected A)
    (v : Psi.Vector A 8 5 3) : ∃ s ∈ small8, s.n = 8 ∧ ∃ f, Reading A s f := by
  have b : slack A ≤ 1 := by unfold slack; rw [v.verts,v.edges,v.cover]; decide
  have cf := cut_free a.ha a.hs b c
  have d : Subcubic A := by
    by_contra h
    obtain ⟨x,dx⟩ := high_of_not_subcubic a b h
    have r := raised a b dx
    have hc : (del A {x}).card = 1 := by have := r.count; have := v.edges; omega
    have := vertices_of_one r.s.adm.ha hc
    have := r.order
    have := v.verts
    omega
  have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
  exact reading_of v eight_test (Octet.proved ⟨al,cf,v⟩)

/-- No three pairwise incompatible points and no two disjoint pairs
whose four cross-prescriptions all fail. -/
private def Safe (A : sys) :=
  (∀ p ∈ verts A, ∀ q ∈ verts A, ∀ r ∈ verts A, Incomp A p q → Incomp A p r →
    Incomp A q r → False) ∧
  (∀ p ∈ verts A, ∀ q ∈ verts A, ∀ r ∈ verts A, ∀ s ∈ verts A, p ≠ q → r ≠ s →
    Incomp A p r → Incomp A p s → Incomp A q r → Incomp A q s → False)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem square_cert : ∀ s ∈ small8, ∀ i ∈ range s.n, ∀ j ∈ range s.n,
    ∀ k ∈ range s.n, ∀ l ∈ range s.n, i ≠ j → k ≠ l →
    entry s.w i &&& entry s.w k = 0 → entry s.w i &&& entry s.w l = 0 →
    entry s.w j &&& entry s.w k = 0 → entry s.w j &&& entry s.w l = 0 → False := by
  decide +kernel

private theorem safe (a : Admissible A) (c : Connected A)
    (v : Psi.Vector A 8 5 3) : Safe A := by
  obtain ⟨s,hs,_,f,u⟩ := octet_read a c v
  constructor
  · intro p hp q hq r hr pq pr qr
    obtain ⟨i,hi,rfl⟩ := u.c.point hp
    obtain ⟨j,hj,rfl⟩ := u.c.point hq
    obtain ⟨k,hk,rfl⟩ := u.c.point hr
    exact octet_cert s hs i (mem_range.mpr hi) j (mem_range.mpr hj) k (mem_range.mpr hk)
      (book.off u.b u.c u.t hi hj pq) (book.off u.b u.c u.t hi hk pr)
      (book.off u.b u.c u.t hj hk qr)
  intro p hp q hq r hr w hw pq rw pr pw qr qw
  obtain ⟨i,hi,rfl⟩ := u.c.point hp
  obtain ⟨j,hj,rfl⟩ := u.c.point hq
  obtain ⟨k,hk,rfl⟩ := u.c.point hr
  obtain ⟨l,hl,rfl⟩ := u.c.point hw
  exact square_cert s hs i (mem_range.mpr hi) j (mem_range.mpr hj) k (mem_range.mpr hk)
    l (mem_range.mpr hl) (fun h => pq (congrArg f h)) (fun h => rw (congrArg f h))
    (book.off u.b u.c u.t hi hk pr) (book.off u.b u.c u.t hi hl pw)
    (book.off u.b u.c u.t hj hk qr) (book.off u.b u.c u.t hj hl qw)

private theorem inside (s : Demands F D) (he : e ∈ D)
    (h : meetingPieces F e ⊆ {A}) : e ⊆ verts A := by
  obtain ⟨J,hj⟩ := s.incident he
  have ej := mem_singleton.mp (h hj)
  subst J
  exact loop_inside ((edge_subset_verts he).trans s.sub)
    (Finset.Subset.antisymm h (singleton_subset_iff.mpr hj))

private theorem no_single (s : Demands F D) (he : e ∈ D)
    (h : meetingPieces F e ⊆ {A}) (ha : A ∈ comps F) (one : A.card = 1) : False := by
  have hs := inside s he h
  obtain ⟨f,rfl⟩ := card_eq_one.mp one
  rw [verts_singleton] at hs
  obtain ⟨u,v,uv,ee⟩ := card_eq_two.mp (s.pairs _ he)
  have hu : u ∈ e := by rw [ee];simp
  have hv : v ∈ e := by rw [ee];simp
  exact s.free e he u hu v hv (adj_iff_incident.mpr ⟨uv,f,
    (isClosedIn_of_mem_comps ha).1 (by simp),hs hu,hs hv⟩)

set_option maxHeartbeats 1800000 in
private theorem octet_seen (s : Demands F D) (ec : comps F = {A,B,C})
    (eq : touched F D = comps F) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (b1 : B.card = 1) (c1 : C.card = 1) (ok : Safe A) :
    (seen F D A).card = 2 := by
  have ha : A ∈ comps F := by rw [ec];simp
  have hb : B ∈ comps F := by rw [ec];simp
  have hc : C ∈ comps F := by rw [ec];simp
  have ta : A ∈ touched F D := eq.symm ▸ ha
  have tb : B ∈ touched F D := eq.symm ▸ hb
  have tc : C ∈ touched F D := eq.symm ▸ hc
  have ma := s.min_seen ta
  have mb := s.min_seen tb
  have mc := s.min_seen tc
  have cd := s.card
  have miss : D \ seen F D A = seen F D B ∩ seen F D C := by
    ext i
    constructor
    · intro hi
      obtain ⟨di,na⟩ := mem_sdiff.mp hi
      have no : A ∉ meetingPieces F i := fun h => na (seen_iff.mpr ⟨di,h⟩)
      have hh := meetingPieces_subset F i
      rw [ec] at hh
      refine mem_inter.mpr ⟨seen_iff.mpr ⟨di,?_⟩,seen_iff.mpr ⟨di,?_⟩⟩
      · by_contra bad
        apply no_single s di _ hc c1
        intro J hj
        rcases mem_insert.mp (hh hj) with rfl|h
        · exact False.elim (no hj)
        rcases mem_insert.mp h with rfl|h
        · exact False.elim (bad hj)
        exact h
      by_contra bad
      apply no_single s di _ hb b1
      intro J hj
      have := hh hj
      simp only [mem_insert,mem_singleton] at this ⊢
      grind
    intro hi
    obtain ⟨bi,ci⟩ := mem_inter.mp hi
    obtain ⟨di,bi⟩ := seen_iff.mp bi
    exact mem_sdiff.mpr ⟨di,fun ai => third_excluded (seen_iff.mp ai).2 bi
      (seen_iff.mp ci).2 ab ac bc (s.at_most_two di)⟩
  have bad4 : ∀ {a b c d : link} {p q : ℝ}, D ⊆ {a,b} ∪ {c} ∪ {d} →
      c ∈ seen F D B → d ∈ seen F D C → p ∈ a → q ∈ b → Incomp A p q := by
    intro a b c d p q sub xc yd xp yq; by_contra no
    exact s.bad (demand_mono (three_choices s.adm.ha ha hb hc ab ac bc
      (pair_meet xp yq no) (s.one (seen_sub xc) (seen_iff.mp xc).2)
        (s.one (seen_sub yd) (seen_iff.mp yd).2)) sub)
  by_contra h
  have cx : (seen F D B ∩ seen F D C).card ≤ 1 := by
    rw [← miss,card_sdiff_of_subset seen_sub];omega
  have mt : ∀ i ∈ D, i ∉ seen F D B ∩ seen F D C → ∃ p ∈ i, p ∈ verts A := by
    intro i di ni
    rw [← miss] at ni
    by_contra h
    exact ni (mem_sdiff.mpr ⟨di,fun ai => h (met_point (seen_iff.mp ai).2)⟩)
  rcases Nat.eq_zero_or_pos (seen F D B ∩ seen F D C).card with hx|hx
  · have un : seen F D B ∪ seen F D C ⊆ D := union_subset seen_sub seen_sub
    have le := card_le_card un
    have k := card_union_add_card_inter (seen F D B) (seen F D C)
    have all := eq_of_subset_of_card_le un (by omega)
    obtain ⟨e,f,ef,eb⟩ := card_eq_two.mp (show (seen F D B).card = 2 by omega)
    obtain ⟨g,h,gh,gc⟩ := card_eq_two.mp (show (seen F D C).card = 2 by omega)
    have be : e ∈ seen F D B := by rw [eb];simp
    have bf : f ∈ seen F D B := by rw [eb];simp
    have cg : g ∈ seen F D C := by rw [gc];simp
    have ch : h ∈ seen F D C := by rw [gc];simp
    have mm : ∀ i ∈ D, ∃ p ∈ i, p ∈ verts A :=
      fun i di => mt i di (by rw [card_eq_zero.mp hx];simp)
    obtain ⟨p,pe,pa⟩ := mm e (seen_sub be)
    obtain ⟨q,qf,qa⟩ := mm f (seen_sub bf)
    obtain ⟨u,ug,ua⟩ := mm g (seen_sub cg)
    obtain ⟨v,vh,va⟩ := mm h (seen_sub ch)
    rw [eb,gc] at all
    refine ok.2 p pa q qa u ua v va
      (s.disjoint_points (seen_sub be) (seen_sub bf) ef pe qf)
      (s.disjoint_points (seen_sub cg) (seen_sub ch) gh ug vh)
      (bad4 ?_ bf ch pe ug) (bad4 ?_ bf cg pe vh)
      (bad4 ?_ be ch qf ug) (bad4 ?_ be cg qf vh)
    all_goals rw [← all];intro i hi;simp only [mem_union,mem_insert,mem_singleton] at hi ⊢;tauto
  obtain ⟨w,ew⟩ := card_eq_one.mp (show (seen F D B ∩ seen F D C).card = 1 by omega)
  obtain ⟨bw,cw⟩ := mem_inter.mp (show w ∈ seen F D B ∩ seen F D C by rw [ew];simp)
  obtain ⟨e,de,eb,en⟩ := s.second tb w
  obtain ⟨f,df,fc,fn'⟩ := s.second tc w
  have be := seen_iff.mpr ⟨de,eb⟩
  have cf := seen_iff.mpr ⟨df,fc⟩
  have ef : e ≠ f := by
    rintro rfl
    exact en (mem_singleton.mp (ew ▸ mem_inter.mpr ⟨be,cf⟩))
  have low : ({e,f,w} : sys) ⊆ D := by simp [insert_subset_iff,de,df,seen_sub bw]
  have size : ({e,f,w} : sys).card = 3 := by
    rw [card_insert_of_notMem (by simp [ef,en]),card_pair fn']
  obtain ⟨g,eg⟩ := card_eq_one.mp
    (show (D \ {e,f,w}).card = 1 by rw [card_sdiff_of_subset low,cd,size])
  have all := sdiff_union_of_subset low
  rw [eg] at all
  have hg : g ∈ D \ {e,f,w} := by rw [eg];simp
  obtain ⟨dg,gn⟩ := mem_sdiff.mp hg
  obtain ⟨p,pe,pa⟩ := mt e de (by rw [ew];simpa using en)
  obtain ⟨q,qf,qa⟩ := mt f df (by rw [ew];simpa using fn')
  obtain ⟨z,zg,za⟩ := mt g dg (by rw [ew];simp_all only [mem_insert,mem_singleton];tauto)
  have pg : ∀ u ∈ g, Incomp A p u := by
    intro u ug
    refine bad4 ?_ bw cf pe ug
    rw [← all];intro i hi;simp only [mem_union,mem_insert,mem_singleton] at hi ⊢;tauto
  have qg : ∀ u ∈ g, Incomp A q u := by
    intro u ug
    refine bad4 ?_ be cw qf ug
    rw [← all];intro i hi;simp only [mem_union,mem_insert,mem_singleton] at hi ⊢;tauto
  have pq : ¬ Incomp A p q := fun h => ok.1 p pa q qa z za h (pg z zg) (qg z zg)
  have sub : g ⊆ verts A := by
    apply inside s dg
    intro J hj
    have hj' := meetingPieces_subset F g hj
    rw [ec] at hj'
    rcases mem_insert.mp hj' with rfl|hj'
    · simp
    exfalso
    apply pq
    rcases mem_insert.mp hj' with rfl|hj'
    · refine bad4 ?_ (seen_iff.mpr ⟨dg,hj⟩) cw pe qf
      rw [← all];intro i hi;simp only [mem_union,mem_insert,mem_singleton] at hi ⊢;tauto
    rw [mem_singleton.mp hj'] at hj
    refine bad4 ?_ bw (seen_iff.mpr ⟨dg,hj⟩) pe qf
    rw [← all];intro i hi;simp only [mem_union,mem_insert,mem_singleton] at hi ⊢;tauto
  obtain ⟨u,v,uv,gu⟩ := card_eq_two.mp (s.pairs _ dg)
  have ug : u ∈ g := by rw [gu];simp
  have vg : v ∈ g := by rw [gu];simp
  exact ok.2 p pa q qa u (sub ug) v (sub vg) (s.disjoint_points de df ef pe qf)
    uv (pg u ug) (pg v vg) (qg u ug) (qg v vg)

/-- Count the vertices outside the octet after assigning some of the four
new edges to it. Each remaining demand meeting the octet uses one vertex. -/
private theorem residual (r : Raised H F D x) (ec : comps F = {A,B,C})
    (b1 : B.card = 1) (c1 : C.card = 1) {K T : sys}
    (ak : A ⊆ K) (left : ∀ d ∈ seen F D A, insert x d ∉ K → d ∈ T)
    (one : ∀ d ∈ T, (d ∩ verts A).card ≤ 1) :
    (verts (H \ K)).card ≤ 7 + T.card := by
  have ha : A ∈ comps F := by rw [ec];simp
  have hb : B ∈ comps F := by rw [ec];simp
  have hc : C ∈ comps F := by rw [ec];simp
  have vb := vertices_of_one (r.s.adm.sub (isClosedIn_of_mem_comps hb).1).ha b1
  have vc := vertices_of_one (r.s.adm.sub (isClosedIn_of_mem_comps hc).1).ha c1
  have full := biUnion_comps r.s.adm.ha.edges_nonempty
  rw [ec] at full
  simp only [biUnion_insert,singleton_biUnion,id_eq] at full
  have vf : verts F = verts A ∪ (verts B ∪ verts C) := by rw [← full,verts_union,verts_union]
  let U := T.biUnion fun d => d ∩ verts A
  have cu : U.card ≤ T.card := by
    calc
    _ ≤ ∑ d ∈ T, (d ∩ verts A).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, 1 := sum_le_sum one
    _ = _ := by simp
  have sub : verts (H \ K) ⊆ insert x ((verts B ∪ verts C) ∪ U) := by
    intro y hy
    obtain ⟨i,hi,yi⟩ := in_verts_iff.mp hy
    obtain ⟨ih,ik⟩ := mem_sdiff.mp hi
    by_cases fi : i ∈ F
    · rw [← full] at fi
      have ibc := (mem_union.mp fi).resolve_left (fun h => ik (ak h))
      have ybc := mem_verts_of_mem ibc yi
      rw [verts_union] at ybc
      exact mem_insert_of_mem (mem_union_left _ ybc)
    obtain ⟨d,dd,rfl⟩ := r.all i ih fi
    rcases mem_insert.mp yi with h|yd
    · exact mem_insert.mpr (Or.inl h)
    have yf := r.s.sub (mem_verts_of_mem dd yd)
    rw [vf] at yf
    apply mem_insert_of_mem
    rcases mem_union.mp yf with ya|ybc
    · have di := left d (seen_iff.mpr ⟨dd,meeting_of_mem ha yd ya⟩) ik
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,di,mem_inter.mpr ⟨yd,ya⟩⟩)
    exact mem_union_left _ ybc
  have := card_le_card sub
  have := card_insert_le x ((verts B ∪ verts C) ∪ U)
  have := card_union_le (verts B ∪ verts C) U
  have := card_union_le (verts B) (verts C)
  omega

private theorem high_split (r : Raised H F D x) (co : Connected H) (sub : H ⊆ O)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6)
    (ec : comps F = {A,B,C}) (eq : touched F D = comps F)
    (v : Psi.Vector A 8 5 3) (b1 : B.card = 1) (c1 : C.card = 1)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (h2 : (seen F D A).card = 2) :
    ∃ u : Occ ℝ, Valid O H u ∧ score H u.1 u.2 = 2 := by
  have ha : A ∈ comps F := by rw [ec];simp
  have af := (isClosedIn_of_mem_comps ha).1
  have ah := af.trans r.sub
  have h3 : (touched F D).card = 3 := by
    rw [eq,ec,card_insert_of_notMem (by simp [ab,ac]),card_pair bc]
  have cap : ∀ d ∈ seen F D A, ¬ d ⊆ verts A → (d ∩ verts A).card ≤ 1 := by
    intro d hd no
    have lt := card_lt_card (show d ∩ verts A ⊂ d from
      ⟨inter_subset_left,fun h => no (h.trans inter_subset_right)⟩)
    rw [r.s.pairs _ (seen_sub hd)] at lt
    omega
  by_cases loop : ∃ e ∈ seen F D A, e ⊆ verts A
  · obtain ⟨e,he,ea⟩ := loop
    obtain ⟨f,hf,fe,both⟩ := card_two_other h2 he
    have ne : ∀ d ∈ seen F D A, d.Nonempty :=
      fun d hd => card_pos.mp (by rw [r.s.pairs _ (seen_sub hd)];decide)
    have fa : ¬ f ⊆ verts A := fun h => r.s.no_two_loops h3 (seen_sub hf) (seen_sub he) fe
      (met_eq_of_sub ha (ne f hf) h) (met_eq_of_sub ha (ne e he) ea)
    let K := insert (insert x e) A
    have kh : K ⊆ H := insert_subset (r.add _ (seen_sub he)) ah
    have km : K.card = 6 := by
      have out : insert x e ∉ A := fun h => r.fresh (verts_mono af
        (mem_verts_of_mem h (mem_insert_self _ _)))
      unfold K; rw [card_insert_of_notMem out,v.edges]
    have kn : (verts K).card ≤ 9 := by
      have h : verts K ⊆ insert x (verts A) := by
        unfold K
        rw [verts_insert]
        exact union_subset (insert_subset_insert _ ea) (subset_insert ..)
      exact (card_le_card h).trans ((card_insert_le ..).trans (by rw [v.verts]))
    have jn := residual r ec b1 c1 (K:=K) (T:={f}) (subset_insert ..)
      (by
        intro d hd out
        rw [both] at hd
        rcases mem_insert.mp hd with rfl|h
        · exact False.elim (out (mem_insert_self _ _))
        exact h)
      (by intro d hd; rw [mem_singleton.mp hd]; exact cap f hf fa)
    rw [card_singleton] at jn
    exact split_score r.adm co sub n m t (union_sdiff_of_subset kh) kn km.le jn
      (by rw [card_sdiff_of_subset kh,m,km])
  push Not at loop
  have kn := residual r ec b1 c1 (T:=seen F D A) (Finset.Subset.refl A)
    (fun _ h _ => h) (fun d hd => cap d hd (loop d hd))
  rw [h2] at kn
  exact split_score r.adm co sub n m t (sdiff_union_of_subset ah) kn
    (by rw [card_sdiff_of_subset ah,m,v.edges]) v.verts.le v.edges.le

theorem high_score (a : Admissible H) (co : Connected H) (sub : H ⊆ O)
    (n : (verts H).card = 15) (m : H.card = 11) (t : tau H = 6) (h : ¬ Subcubic H) :
    ∃ u : Occ ℝ, Valid O H u ∧ score H u.1 u.2 = 2 := by
  have b : slack H ≤ 1 := by unfold slack;omega
  obtain ⟨x,dx⟩ := high_of_not_subcubic a b h
  have r := raised a b dx
  have eq := Finset.Subset.antisymm (touch_sub (D:=linkDemands H (del H {x})))
    (connected_meeting_links co (del_strict (mem_verts_of_deg_pos (by omega : 0 < deg H x))))
  obtain ⟨A,B,C,ec,v,b1,c1,ab,ac,bc⟩ := split_high r eq n m t
  have ha : A ∈ comps (del H {x}) := by rw [ec];simp
  have sa := safe (r.s.adm.sub (isClosedIn_of_mem_comps ha).1)
    (connected_component r.s.adm.ha ha) v
  exact high_split r co sub n m t ec eq v b1 c1 ab ac bc
    (octet_seen r.s ec eq ab ac bc b1 c1 sa)

end JSP621.Check15

namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing
variable {H O : sys}

/-- All connected admissible critical pieces on at most eighteen vertices
satisfy the unit-cost score inequality for every ambient family. -/
theorem next_core (a : Admissible H) (co : Connected H) (r : Critical H)
    (sub : H ⊆ O) (hn : (verts H).card ≤ 18) : Score.Core unitCost O H :=
  next_core_except a co r sub hn (fun n m t =>
    fifteen_except_high a co r sub n m t (Check15.high_score a co sub n m t))

#print axioms Check15.high_score
#print axioms next_core
end JSP621
