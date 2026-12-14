module
public import JSP621.EssentialClean

/-! At an essential cubic point, a proper critical reduction has
one or two extra deletions. Every component must attain equality
in its local bound and must have two slots. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {N K C : System α}
  {x : α} {Q : Finset (Occ α)} {c : System α → ℕ}

structure TiedCut (N : System α) (x : α) (K : System α) (c : System α → ℕ) : Prop
    extends EssentialCut N x K c where
  tie : ∀ C ∈ comps K, c C = 2 ∧ ((incidences N C).card : ℤ) = 3 * (value unitCost C - 1)
  cases : ((comps K).card = 1 ∧ value unitCost K = 4 ∧ (N \ K).card = 4) ∨
    ((comps K).card = 2 ∧ value unitCost K = 6 ∧ (N \ K).card = 5)

theorem EssentialCut.tied (d : EssentialCut N x K c) (h : EssentialHost N x)
    (hx : x ∈ verts N) (dx : deg N x = 3) (ne : K ≠ del N {x}) : TiedCut N x K c := by
  have kn := (h.adm.mono d.sub).edges_nonempty
  have degree := d.degree
  have bal := d.bal
  have cap := d.cap
  have charge := d.charge
  have pos := d.pos
  have extra := card_sdiff_add_card_eq_card d.sub
  have sm := card_lt_card (show K ⊂ del N {x} from lt_of_le_of_ne d.sub ne)
  have notsat : (∑ C ∈ comps K, c C) ≠ 3 := by
    intro sat
    have b : BareCut N x K c := ⟨d.sub,d.critical,d.drop,d.lost,d.sharp,d.pos,
      Or.inr (Or.inl ⟨dx,by omega,sat,by omega⟩)⟩
    exact b.no_sat_at h.toEssentialStage hx h.rob sat
  have all : ∀ C ∈ comps K, c C = 2 ∧ ((incidences N C).card : ℤ) =
      3 * (value unitCost C - 1) := by
    intro C hc
    have equality := (d.sharp _ hc).2.2.1
    have tie : 6 * value unitCost C = 2 * ((incidences N C).card : ℤ) + 3 * c C := by
      apply le_antisymm equality
      by_contra! lo
      have lt := sum_lt_sum (s := comps K) (fun D hm => (d.sharp D hm).2.2.1) ⟨C,hc,lo⟩
      simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at lt
      have := positions_bound N K
      omega
    have two := ((d.sharp _ hc).2.2.2 tie).1
    exact ⟨two,by omega⟩
  refine ⟨d,all,?_⟩
  have cnt : (∑ C ∈ comps K, c C) = (comps K).card * 2 := by
    rw [sum_congr rfl (show ∀ C ∈ comps K, c C = 2 from fun _ hc => (all _ hc).1),
      sum_const,smul_eq_mul]
  have := card_eq_card_del_add_deg N x
  have := card_sdiff_add_card_eq_card (d.sub.trans (del_subset _ _))
  omega

theorem TiedCut.min_links (d : TiedCut N x K c) (h : EssentialHost N x) (hx : x ∈ verts N)
    (hc : C ∈ comps K) : 3 ≤ (links N C).card := by
  have s := lt_of_le_of_lt ((isClosedIn_of_mem_comps hc).1.trans d.sub) (del_strict hx)
  have b := strict_matching h.co h.hn h.cr {C} c (singleton_nonempty _)
    (by simpa using And.intro (nonempty_of_mem_comps hc) s)
    (by simp) (by simpa using (d.sharp _ hc).2.1.capacity)
  rw [sum_singleton,singleton_biUnion] at b
  rw [(d.tie _ hc).1] at b
  exact b

structure FullPositions (N C : System α) (Q : Finset (Occ α)) : Prop where
  best : Maximizing N C Q
  gap2 : gap C Q = 2
  full : ∀ a ∈ Q, score C a.1 a.2 = 2
  count : (Q.card : ℤ) = value unitCost C - 1
  card : ∀ a ∈ Q, (positions (N \ C) a.2).card = 3
  cover : Q.biUnion (fun a => positions (N \ C) a.2) = incidences N C

theorem TiedCut.packing (d : TiedCut N x K c) (h : EssentialHost N x)
    (hc : C ∈ comps K) (v : 3 ≤ value unitCost C) :
    ∃ Q, FullPositions N C Q ∧ Step C C Q := by
  have cs := (isClosedIn_of_mem_comps hc).1.trans d.sub
  have s := cs.trans (del_subset _ _)
  have kn := (h.adm.mono d.sub).edges_nonempty
  have cc := d.critical.component kn hc
  have co := component_connected kn hc
  obtain ⟨Q,hq⟩ := exists_maximizing N C
  have num := h.ih C cs cc co Q hq
  have size := (d.tie _ hc).2
  have high := num.1.resolve_right (by intro e;omega)
  have bound := h.rob.budget s hq
  have two : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  have eq : gap C Q = 2 := by unfold gap excess;unfold excess at high;omega
  have full := num.2 eq
  have n : (Q.card : ℤ) = value unitCost C - 1 := by unfold excess at high;omega
  let D := fun a : Occ α => positions (N \ C) a.2
  have lower : ∀ a ∈ Q, 3 ≤ (D a).card :=
    fun _ ha => h.rob.intact s (hq.1.1 _ ha) (full _ ha)
  have sub : Q.biUnion D ⊆ incidences N C := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact positions_subset _ (hq.1.1 _ ha).support hi
  have union : (Q.biUnion D).card = ∑ a ∈ Q, (D a).card :=
    card_biUnion (disjoint_positions _ hq.1.2)
  have sm := sum_le_sum (s := Q) (f := fun _ => 3) lower
  rw [sum_const,smul_eq_mul] at sm
  have le := card_le_card sub
  have all : Q.biUnion D = incidences N C := eq_of_subset_of_card_le sub (by omega)
  refine ⟨Q,⟨hq,eq,full,n,?_,all⟩,h.step cs cc co hq⟩
  intro a ha
  apply le_antisymm _ (lower _ ha)
  by_contra! more
  have lt := sum_lt_sum (s := Q) (f := fun _ => 3) lower ⟨a,ha,more⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

end JSP621.Score
