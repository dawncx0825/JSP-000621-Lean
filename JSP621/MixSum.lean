module
public import JSP621.MixData

/-!
A single new edge may cost four units in its component. Elsewhere the
strict matching bound charges only deleted ordinary edges. Restoring the
original defect supplies one further unit.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G L M C : System α} {a : Occ α}
  {P Q : Finset (Occ α)} {T : Finset α}

structure MixLocal (H G L : System α) (a : Occ α) (P : Finset (Occ α))
    (T : Finset α) : Prop where
  st : Step H H P
  eq : gap H P = 2
  valid : Valid H H a
  one : score H a.1 a.2 = 1
  old : G ⊆ del H a.2
  new : L ⊆ insert T G
  lt : T ∈ L
  out : T ∉ H
  cr : Critical L
  cl : InA L
  sep : Disjoint (verts L) a.2
  gain : 2 * value unitCost H + 4 * (G \ L).card ≤ 2 * value unitCost L
  lost : 1 ≤ (G \ L).card
  bound : (positions (G \ L) (verts L)).card + 1 ≤ 3 * (G \ L).card
  restore : ∀ z ∈ verts L, deg (H \ G) z ≤ deg ({T} : System α) z

private theorem MixLocal.rescore (m : MixLocal H G L a P T) (hc : C ∈ comps L)
    (tc : T ∈ C) (hq : Family G C Q) :
    amount C Q ≤ amount H Q + (positions (G \ L) (verts C)).card := by
  have gh := m.old.trans (del_subset _ _)
  have cs := (isClosedIn_of_mem_comps hc).1
  have nt : T ∉ G := fun h => m.out (gh h)
  have diff : C \ (G ∩ C) = {T} := by
    ext e
    simp only [mem_sdiff,mem_inter,mem_singleton]
    constructor
    · rintro ⟨he,hn⟩
      exact (mem_insert.mp (m.new (cs he))).resolve_right (fun h => hn ⟨h,he⟩)
    · rintro rfl
      exact ⟨tc,fun h => nt h.1⟩
  have loc : ∀ d ∈ Q, score C d.1 d.2 ≤ score H d.1 d.2 + (positions (G \ L) d.2).card := by
    intro d hd
    have hv := hq.1 d hd
    have vs := hv.support.trans (verts_mono cs)
    have dr : (positions (H \ G) d.2).card ≤ (positions {T} d.2).card := by
      rw [incidence_degree,incidence_degree]
      exact sum_le_sum fun _ hz => m.restore _ (vs hz)
    have rem : positions (G \ (G ∩ C)) d.2 ⊆ positions (G \ L) d.2 := by
      intro i hi
      obtain ⟨he,hx⟩ := mem_sigma.mp hi
      obtain ⟨hg,hn⟩ := mem_sdiff.mp he
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hg,fun hl => hn (mem_inter.mpr ⟨hg,
        (isClosedIn_of_mem_comps hc).2 _ hl (not_disjoint_iff.mpr
          ⟨i.2,(mem_inter.mp hx).1,hv.support (mem_inter.mp hx).2⟩)⟩)⟩,hx⟩
    have both := subset_inter hv.1 hv.2.1
    have r1 := positions_add (inter_subset_left : G ∩ C ⊆ G) both d.2
    have r2 := positions_add (inter_subset_right : G ∩ C ⊆ C) both d.2
    rw [diff] at r2
    have r3 := positions_add gh hv.1 d.2
    have := card_le_card rem
    unfold score
    omega
  have hs := sum_le_sum loc
  rw [sum_add_distrib] at hs
  have sub : Q.biUnion (fun d => positions (G \ L) d.2) ⊆ positions (G \ L) (verts C) := by
    intro i hi
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
    exact positions_subset _ (hq.1 _ hd).support hi
  have n := card_le_card sub
  rw [card_biUnion (disjoint_positions (G \ L) hq.2)] at n
  exact hs.trans (Nat.add_le_add_left n _)

private theorem MixLocal.side (m : MixLocal H G L a P T) (hc : C ∈ comps L) (nt : T ∉ C) :
    C ⊆ G ∧ C ⊂ H ∧ incidences H C ⊆ positions (G \ L) (verts C) ∧ links H C ⊆ G \ L := by
  have cs := (isClosedIn_of_mem_comps hc).1
  have cg : C ⊆ G := by
    intro e he
    exact (mem_insert.mp (m.new (cs he))).resolve_left (fun h => nt (h ▸ he))
  have sub : incidences H C ⊆ positions (G \ L) (verts C) := by
    intro i hi
    obtain ⟨he,hx⟩ := mem_sigma.mp (component_positions (H := H) hc hi)
    obtain ⟨hh,hn⟩ := mem_sdiff.mp he
    refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨?_,hn⟩,hx⟩
    by_contra hg
    have hxt : i.2 ∉ T := fun h => nt ((isClosedIn_of_mem_comps hc).2 _ m.lt
      (not_disjoint_iff.mpr ⟨i.2,h,(mem_inter.mp hx).2⟩))
    have h0 : deg ({T} : System α) i.2 = 0 := by simp [deg,hxt]
    have h1 := m.restore _ (verts_mono cs (mem_inter.mp hx).2)
    have h2 := one_le_deg (mem_verts_of_mem (mem_sdiff.mpr ⟨hh,hg⟩) (mem_inter.mp hx).1)
    omega
  refine ⟨cg,lt_of_le_of_lt (cg.trans m.old) (del_ssubset m.valid.support m.valid.nonempty),sub,?_⟩
  intro e he
  obtain ⟨he,z,hz⟩ := mem_filter.mp he
  exact (mem_sigma.mp (sub (show (⟨e,z⟩ : Position α) ∈ incidences H C from
    mem_sigma.mpr ⟨he,hz⟩))).1

private theorem MixLocal.piece (m : MixLocal H G L a P T)
    (special : ∀ C ∈ comps L, T ∈ C → ∃ Q, Family G C Q ∧
      (gap C Q ≤ 4 ∨ gap C Q ≤ 6 ∧ Q = ∅ ∧ 1 ≤ (positions (G \ L) (verts C)).card))
    (hc : C ∈ comps L) :
    ∃ Q, ∃ c : ℕ, Family G C Q ∧ (T ∈ C → c = 4) ∧ (T ∉ C → Slots H C c) ∧
      2 * value unitCost C + 1 ≤ (amount H Q : ℤ) + c + (positions (G \ L) (verts C)).card +
        (if T ∈ C then ((comps L).card : ℤ) else 0) := by
  have kn := m.cl.edges_nonempty
  have cc := m.cr.component kn hc
  have co := component_connected kn hc
  by_cases tc : T ∈ C
  · obtain ⟨Q,hq,b⟩ := special C hc tc
    have tr := m.rescore hc tc hq
    refine ⟨Q,4,hq,fun _ => rfl,fun n => (n tc).elim,?_⟩
    rw [ite_eq_left tc]
    have n := card_pos.mpr (show (comps L).Nonempty from ⟨C,hc⟩)
    rcases b with lo|⟨lo,emp,pos⟩
    · unfold gap excess at lo
      omega
    have zero : amount C Q = 0 := by simp [emp,amount,total]
    unfold gap excess at lo
    have big : 2 ≤ (comps L).card := by
      by_contra! low
      have singleton : comps L = {C} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr hc) (by rw [card_singleton];omega)).symm
      have eq := value_sum unitCost kn
      rw [singleton,sum_singleton] at eq
      have gain := m.gain
      have lost := m.lost
      have hf : Family H H {a} := ⟨by simpa using m.valid,by simp⟩
      have hp := m.st.hp.2.2 _ hf
      have pos : 1 ≤ amount H P := by
        have single : amount H {a} = 1 := by simp [amount,total,m.one]
        exact single ▸ hp
      have num := m.eq
      unfold gap excess at num
      omega
    omega
  obtain ⟨cg,sc,sub,-⟩ := m.side hc tc
  obtain ⟨Q,hq,pair⟩ := m.st.pairs C sc cc co
  obtain ⟨c,slots,le⟩ := twin_piece unitCost (fun _ _ => le_rfl) m.st.co
    m.st.ha.edges_nonempty m.st.cr (fun _ he => (m.st.ha.1.card3 _ he).le) m.st.ih sc cc co hq pair
  have := card_le_card sub
  exact ⟨Q,c,⟨fun d hd => ⟨(hq.1.1 d hd).2.1.trans cg,(hq.1.1 d hd).2⟩,hq.1.2⟩,
    fun h => (tc h).elim,fun _ => slots,by rw [ite_eq_right tc];omega⟩

private theorem MixLocal.cap (m : MixLocal H G L a P T) (c : System α → ℕ)
    (special : ∀ C ∈ comps L, T ∈ C → c C = 4)
    (other : ∀ C ∈ comps L, T ∉ C → Slots H C (c C)) :
    (∑ C ∈ comps L, c C) ≤ 3 + (G \ L).card := by
  have kn := m.cl.edges_nonempty
  obtain ⟨A,ka,ta⟩ := mem_biUnion.mp (show T ∈ (comps L).biUnion id by
    rw [biUnion_comps kn]
    exact m.lt)
  change T ∈ A at ta
  let D := (comps L).erase A
  have nt : ∀ C ∈ D, T ∉ C := fun C hc ht => disjoint_left.mp
    (disjoint_of_comps kn (mem_of_mem_erase hc) ka (mem_erase.mp hc).1) ht ta
  have b : ∑ C ∈ D, c C < (G \ L).card := by
    rcases D.eq_empty_or_nonempty with he|ne
    · rw [he,sum_empty]
      exact m.lost
    have strict := strict_matching m.st.co m.st.ha.edges_nonempty m.st.cr D c ne
      (fun C hc => ⟨nonempty_of_mem_comps (mem_of_mem_erase hc),
        (m.side (mem_of_mem_erase hc) (nt C hc)).2.1⟩)
      (fun _ hc _ hd => disjoint_verts_of_comps (mem_of_mem_erase hc) (mem_of_mem_erase hd))
      (fun C hc => (other C (mem_of_mem_erase hc) (nt C hc)).capacity)
    apply strict.trans_le
    apply card_le_card
    intro e he
    obtain ⟨C,hc,he⟩ := mem_biUnion.mp he
    exact (m.side (mem_of_mem_erase hc) (nt C hc)).2.2.2 he
  rw [← add_sum_erase _ _ ka,special A ka ta]
  change 4 + ∑ C ∈ D, c C ≤ _
  omega

private theorem MixLocal.worth (m : MixLocal H G L a P T)
    (R : System α → Finset (Occ α)) (hr : ∀ C ∈ comps L, Family G C (R C)) :
    1 + (∑ C ∈ comps L, amount H (R C)) ≤ amount H P := by
  have gh := m.old.trans (del_subset _ _)
  have hf := (join_families (Subset.refl L) hr).1
  have family : Family H H ((comps L).biUnion R) :=
    ⟨fun d hd => ⟨(hf.1 _ hd).1.trans gh,(hf.1 _ hd).1.trans gh,(hf.1 _ hd).2.2⟩,hf.2⟩
  have dis : (comps L : Set (System α)).PairwiseDisjoint R := by
    intro C hc D hd ne
    apply disjoint_left.mpr
    intro d h1 h2
    obtain ⟨z,hz⟩ := ((hr _ hc).1 _ h1).nonempty
    exact disjoint_left.mp (disjoint_verts_of_comps hc hd ne)
      (((hr _ hc).1 _ h1).support hz) (((hr _ hd).1 _ h2).support hz)
  obtain ⟨f,u,d⟩ := m.valid.defect m.one
  obtain ⟨ff,eq⟩ := d.add family (fun _ hd => m.sep.symm.mono_right ((hf.1 _ hd).support))
  have := m.st.hp.2.2 _ ff
  rw [eq] at this
  unfold amount total at this ⊢
  rw [sum_biUnion dis] at this
  exact this

theorem MixLocal.impossible (m : MixLocal H G L a P T)
    (special : ∀ C ∈ comps L, T ∈ C → ∃ Q, Family G C Q ∧
      (gap C Q ≤ 4 ∨ gap C Q ≤ 6 ∧ Q = ∅ ∧ 1 ≤ (positions (G \ L) (verts C)).card)) :
    False := by
  choose! R c data using fun C (hc : C ∈ comps L) => m.piece special hc
  have hcap := m.cap c (fun _ hc => (data _ hc).2.1) (fun _ hc => (data _ hc).2.2.1)
  have hworth := m.worth R (fun _ hc => (data _ hc).1)
  have hsum := sum_le_sum (s := comps L) fun _ hc => (data _ hc).2.2.2
  have kn := m.cl.edges_nonempty
  obtain ⟨A,ka,ta⟩ := mem_biUnion.mp (show T ∈ (comps L).biUnion id by
    rw [biUnion_comps kn]
    exact m.lt)
  have indicator : (∑ C ∈ comps L, if T ∈ C then ((comps L).card : ℤ) else 0) =
      ((comps L).card : ℤ) := by
    rw [sum_eq_single_of_mem A ka,ite_eq_left (show T ∈ A from ta)]
    exact fun C hc ne => ite_eq_right fun ht => disjoint_left.mp (disjoint_of_comps kn hc ka ne) ht ta
  rw [sum_add_distrib,← mul_sum,value_sum _ kn,sum_const,nsmul_eq_mul,mul_one,
    sum_add_distrib,indicator,sum_add_distrib,sum_add_distrib,
    ← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum] at hsum
  have dis : (comps L : Set (System α)).PairwiseDisjoint verts :=
    fun _ hc _ hd => disjoint_verts_of_comps hc hd
  have pos : (comps L).biUnion (fun C => positions (G \ L) (verts C)) ⊆
      positions (G \ L) (verts L) := by
    intro i hi
    obtain ⟨C,hc,hi⟩ := mem_biUnion.mp hi
    exact positions_subset _ (verts_mono (isClosedIn_of_mem_comps hc).1) hi
  have hn := card_le_card pos
  rw [card_biUnion (disjoint_positions (G \ L) dis)] at hn
  change (∑ x ∈ comps L, (positions (G \ L) (verts x)).card) ≤ (positions (G \ L) (verts L)).card at hn
  have gain := m.gain
  have bound := m.bound
  have eq := m.eq
  unfold gap excess at eq
  omega

theorem mix_special (first : FirstQ M) (hs : H ⊆ M) (cl : ClassQ C)
    (sc : size C < size H) (cc : Critical C) (co : Connected C)
    (cs : C ⊆ insert T G) : ∃ Q, Maximizing G C Q ∧ gap C Q ≤ 4 := by
  have core := first.smaller C cl (sc.trans_le (size_sub hs)) C (Subset.refl _) cc co
  obtain ⟨Q,hq⟩ := exists_maximizing G C
  obtain ⟨R,hr⟩ := exists_maximizing C C
  have h := forget_amount (fun _ he => (cl.1.1.card3 _ he).le) hr.1 hq
  have b : (C \ G).card ≤ 1 := by
    apply card_le_one.mpr
    have hi : ∀ e ∈ C \ G, e = T := fun _ he =>
      (mem_insert.mp (cs (mem_sdiff.mp he).1)).resolve_right (mem_sdiff.mp he).2
    exact fun _ he _ hf => (hi _ he).trans (hi _ hf).symm
  refine ⟨Q,hq,?_⟩
  unfold gap excess
  rcases (core R hr).1 with w|⟨w,-⟩
  · unfold excess at w
    omega
  · omega

theorem MixData.impossible (m : MixData H G L a P T) (first : FirstQ M) (hs : H ⊆ M) :
    False := by
  have ml : MixLocal H G L a P T := ⟨m.st,m.eq,m.valid,m.one,m.old,m.new,m.lt,m.out,
    m.cr,m.cl.1,m.sep,m.gain,m.lost,m.bound,m.restore⟩
  apply ml.impossible
  intro C hc _
  have cs := (isClosedIn_of_mem_comps hc).1
  have kn := m.cl.1.edges_nonempty
  obtain ⟨Q,hq,b⟩ := mix_special first hs (m.cl.sub cs) ((size_sub cs).trans_lt m.small)
    (m.cr.component kn hc) (component_connected kn hc) (cs.trans m.new)
  exact ⟨Q,hq.1,Or.inl b⟩

end JSP621.Score
