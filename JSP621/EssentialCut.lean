module
public import JSP621.P3Delete
public import JSP621.TerminalTriple

/-! Deletion at a point whose removal restores admissibility.
All appeals to induction concern subsets of the deletion. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G N K C : System α} {T : Finset α}
  {x : α} {Q : Finset (Occ α)} {c : System α → ℕ}

structure EssentialStage (N : System α) (x : α) : Prop where
  lin : IsL3 N
  co : Connected N
  cr : Critical N
  adm : InA (del N {x})
  ih : ∀ C ⊆ del N {x}, Critical C → Connected C → Core unitCost N C

structure EssentialHost (N : System α) (x : α) : Prop extends EssentialStage N x where
  rob : Robust N
  val : value unitCost N = 3

theorem TerminalTriple.host (a : TerminalTriple H G T) (first : FirstQ H)
    (rob : Robust (insert T G)) (ok : ClassQ (del (insert T G) {x})) :
    EssentialHost (insert T G) x := by
  refine ⟨⟨a.linear,a.co,a.crit,ok.1,?_⟩,rob,a.val⟩
  intro C sc cc co
  have sub := sc.trans (del_subset _ _)
  have lt := (size_sub sub).trans_lt (show size (insert T G) < size H from by
    have := a.small
    omega)
  exact (ClassRestriction sub).mpr (first.smaller C (ok.sub sc) lt C (Subset.refl _) cc co)

theorem FirstQ.stage (h : FirstQ N) (hx : x ∈ verts N) : EssentialStage N x :=
  ⟨h.cl.1.1,h.co,h.cr,h.cl.1.mono (del_subset _ _),
    fun C sc => h.ih C (lt_of_le_of_lt sc (del_strict hx))⟩

theorem EssentialStage.hn (h : EssentialStage N x) : ∀ e ∈ N, e.Nonempty :=
  fun _ he => card_pos.mp (by rw [h.lin.card3 _ he];decide)

theorem EssentialStage.step (h : EssentialStage N x) (s : C ⊆ del N {x}) (cc : Critical C)
    (co : Connected C) (hq : Maximizing N C Q) : Step C C Q := by
  refine ⟨h.adm.mono s,co,cc,?_,hq.restrict (s.trans (del_subset _ _))⟩
  intro D sd cd do'
  exact (ClassRestriction sd.1).mpr ((ClassRestriction ((sd.1.trans s).trans (del_subset _ _))).mp
    (h.ih D (sd.1.trans s) cd do'))

theorem EssentialHost.sharp (h : EssentialHost N x) (hx : x ∈ verts N)
    (s : C ⊆ del N {x}) (cc : Critical C) (co : Connected C) :
    ∃ k, Sharp N C k ∧ (LeafHit N C →
      6 * value unitCost C < 2 * ((incidences N C).card : ℤ) + 3 * k) := by
  have sc : C ⊂ N := lt_of_le_of_lt s (del_strict hx)
  obtain ⟨R,hr⟩ := exists_maximizing N C
  have a := h.adm.mono s
  have num := h.ih C s cc co R hr
  have ht : ∀ u ∈ R, 3 ≤ (positions (N \ u.1) u.2).card :=
    fun _ hu => h.rob _ ((hr.1.1 _ hu).mono sc.1)
  have he : excess (value unitCost C) (amount C R) = 2 →
      (∀ u ∈ R, score C u.1 u.2 = 2) ∧ IntactPairs C R Prod.fst Prod.snd :=
    fun eq => ⟨num.2 eq,weak_intact unitCost (fun _ _ => le_rfl) co a.edges_nonempty cc
      (fun e hh => (a.1.card3 e hh).le) ((nonnegative_iff hr).mpr (by omega))
      (fun D sd => h.ih D (sd.1.trans s)) R hr.1⟩
  obtain ⟨k,slot,slots,le,tie⟩ := sharper (F := Prod.fst) (I := Prod.snd)
    h.co h.hn h.cr sc co.1 cc (fun u hu => (hr.1.1 u hu).2.1)
    (fun u hu => (hr.1.1 u hu).support) hr.1.2 hr.2.1 ht (value unitCost C) num.1 he
  have free : 6 * value unitCost C = 2 * ((incidences N C).card : ℤ) + 3 * k →
      Free N C → value unitCost C = 2 := by
    intro eq f
    obtain ⟨-,_,alt⟩ := tie eq
    rcases alt with v|⟨cnt,full⟩
    · exact v.1
    have pos := f.contact_lt h.rob sc.1 hr
    have sum : amount C R = R.card * 2 := by
      unfold amount total
      rw [sum_congr rfl full,sum_const,smul_eq_mul]
    omega
  refine ⟨k,⟨slot,slots,le,fun eq => ⟨(tie eq).1,free eq⟩⟩,?_⟩
  intro leaf
  apply lt_of_le_of_ne le
  intro eq
  have lo := num.1.resolve_right (fun t => leaf.incompatible a t.2.2)
  have tv := free eq leaf.free
  have pos := leaf.free.contact_lt h.rob sc.1 hr
  have cnt : amount C R ≤ 2 * R.card := total_le_twice C R Prod.fst Prod.snd
  have := (tie eq).1
  unfold excess at lo
  omega

structure EssentialCut (N : System α) (x : α) (K : System α) (c : System α → ℕ) : Prop where
  sub : K ⊆ del N {x}
  critical : Critical K
  drop : tau N = tau K + 1
  lost : verts N \ verts K = {x}
  sharp : ∀ C ∈ comps K, Sharp N C (c C)
  pos : (incidences N K).card = 2 * deg N x + 3 * (del N {x} \ K).card
  cap : (∑ C ∈ comps K, c C) < deg N x + (del N {x} \ K).card
  bal : value unitCost K = 2 * (deg N x : ℤ) - 4 + 2 * (del N {x} \ K).card
  charge : 6 * value unitCost K ≤ 2 * ((incidences N K).card : ℤ) +
    3 * (∑ C ∈ comps K, c C : ℕ)
  strict_leaf : NearLow N x → 6 * value unitCost K < 2 * ((incidences N K).card : ℤ) +
    3 * (∑ C ∈ comps K, c C : ℕ)
  degree : 5 * deg N x + 3 * (del N {x} \ K).card ≤ 21

private theorem EssentialHost.lost_budget (h : EssentialHost N x) (sub : K ⊆ N) :
    (incidences N K).card + (∑ x ∈ verts N \ verts K, deg N x) =
      3 * (N \ K).card := by
  have he : ∀ x ∈ verts N \ verts K, deg N x = deg (N \ K) x := by
    intro x hx
    unfold deg
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun hk =>
        (mem_sdiff.mp hx).2 (mem_verts_of_mem hk hxe)⟩,hxe⟩
    intro he
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  unfold incidences
  rw [incidence_degree,sum_congr rfl he,add_comm,sum_sdiff (verts_mono sub),
    sum_deg_over (verts_mono (show N \ K ⊆ N from sdiff_subset)),
    sum_congr rfl (show ∀ e ∈ N \ K, e.card = 3 from
      fun _ he => h.lin.card3 _ (mem_sdiff.mp he).1),sum_const,smul_eq_mul,mul_comm]

theorem EssentialHost.cut (h : EssentialHost N x) (hx : x ∈ verts N) (dx : 3 ≤ deg N x)
    (hk : K ⊆ del N {x}) (tk : tau K = tau (del N {x})) (ck : Critical K) :
    ∃ c, EssentialCut N x K c := by
  have s : K ⊂ N := lt_of_le_of_lt hk (del_strict hx)
  have kn := (h.adm.mono hk).edges_nonempty
  have drop : tau N = tau K + 1 := by
    have := h.cr.strict_drop h.hn s
    have := tau_le_tau_del_add_one h.hn x
    omega
  choose! c sh using fun C (hc : C ∈ comps K) =>
    h.sharp hx ((isClosedIn_of_mem_comps hc).1.trans hk)
      (ck.component kn hc) (component_connected kn hc)
  have cap : (∑ C ∈ comps K, c C) < (N \ K).card := by
    rcases (comps K).eq_empty_or_nonempty with he | he
    · rw [he,sum_empty]
      exact card_pos.mpr (sdiff_nonempty.mpr s.2)
    exact (strict_matching h.co h.hn h.cr _ c he
      (fun C hc => ⟨nonempty_of_mem_comps hc,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hc).1 s⟩)
      (fun _ hu _ hv hn => disjoint_verts_of_comps hu hv hn)
      (fun C hc => (sh C hc).1.2.1.capacity)).trans_le (card_le_card (surviving_links N K))
  have sm := sum_le_sum (s := comps K) (fun C hc => (sh C hc).1.2.2.1)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at sm
  have pos := positions_bound N K
  have budget := h.lost_budget s.1
  have edges := card_eq_card_del_add_deg N x
  have extra := card_sdiff_add_card_eq_card hk
  have cut := card_sdiff_add_card_eq_card s.1
  have verts' := card_sdiff_add_card_eq_card (verts_mono s.1)
  have incl := (removed_subset (singleton_subset_iff.mpr hx)).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hv := card_le_card incl
  have hd := sum_le_sum_of_subset (f := deg N) incl
  rw [card_singleton] at hv
  rw [sum_singleton] at hd
  have val := h.val
  rw [ordinary_value] at val
  have vk := ordinary_value K
  have lost : verts N \ verts K = {x} :=
    (eq_of_subset_of_card_le incl (by rw [card_singleton];omega)).symm
  rw [lost,sum_singleton] at budget
  rw [lost,card_singleton] at verts'
  refine ⟨c,hk,ck,drop,lost,fun C hc => (sh C hc).1,by omega,by omega,by omega,by omega,
    ?_,by omega⟩
  intro low
  obtain ⟨C,hc,hl⟩ := low.leaf hk lost
  have lt := sum_lt_sum (s := comps K) (fun D hm => (sh D hm).1.2.2.1) ⟨C,hc,(sh _ hc).2 hl⟩
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at lt
  omega

theorem EssentialCut.toP3 (d : EssentialCut N x K c)
    (hd : deg N x = 4 ∨ deg N x = 3 ∧ NearLow N x) : P3Cut N x K c := by
  have dx := hd.imp_right And.left
  refine ⟨d.sub,d.critical,d.drop,d.lost,d.sharp,
    fun h => (hd.resolve_left (by omega)).2.leaf d.sub d.lost,d.pos,?_⟩
  have cap := d.cap
  have bal := d.bal
  have pos := d.pos
  have charge := d.charge
  have hk := card_sdiff_add_card_eq_card d.sub
  have none : (del N {x} \ K).card = 0 → K = del N {x} :=
    fun _ => eq_of_subset_of_card_le d.sub (by omega)
  rcases hd with high|⟨low,near⟩
  · exact Or.inl ⟨high,none (by omega),by omega,by omega⟩
  have := d.strict_leaf near
  by_cases h0 : (del N {x} \ K).card = 0
  · exact Or.inr (Or.inr ⟨low,none h0,by omega,by omega,by omega⟩)
  exact Or.inr (Or.inl ⟨low,by omega,by omega,by omega⟩)

end JSP621.Score
