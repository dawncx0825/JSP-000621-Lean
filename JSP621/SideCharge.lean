module
public import JSP621.TerminalInsert

/-! A collection of side components in a modified system. Their old
links are counted in an arbitrary critical host. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H A K S : System α}

noncomputable def sideVerts (K S : System α) := ((comps K).erase S).biUnion verts

theorem side_charge (h : FirstQ H) (ah : A ⊆ H) (ca : Critical A) (co : Connected A)
    (kn : ∀ e ∈ K, e.Nonempty) (ck : Critical K) (hs : S ∈ comps K)
    (sub : ∀ C ∈ (comps K).erase S, C ⊂ A)
    (nil : ∀ C ∈ (comps K).erase S, ∀ a, Valid A C a → score A a.1 a.2 = 0)
    {j : ℕ} (cnt : (A \ K).card ≤ j + 2) :
    2 * value unitCost K ≤ 2 * value unitCost S + (j : ℤ) +
      (positions (A \ K) (sideVerts K S)).card := by
  classical
  let L := (comps K).erase S
  have an := (h.cl.1.mono ah).edges_nonempty
  have sum : ∑ C ∈ L, value unitCost C + value unitCost S = value unitCost K :=
    (sum_erase_add _ _ hs).trans (value_sum _ kn)
  rcases L.eq_empty_or_nonempty with emp|ne
  · rw [emp,sum_empty] at sum
    omega
  have ih : ∀ C ⊂ A, Critical C → Connected C → Core unitCost A C := by
    intro C sc cc cco
    exact (ClassRestriction sc.1).mpr ((ClassRestriction (sc.1.trans ah)).mp
      (h.ih C (lt_of_lt_of_le sc ah) cc cco))
  have piece : ∀ C ∈ L, ∃ c, Slots A C c ∧ 2 * value unitCost C + 1 ≤
      (c : ℤ) + (incidences A C).card := by
    intro C hc
    have cc := ck.component kn (mem_of_mem_erase hc)
    have cd := component_connected kn (mem_of_mem_erase hc)
    obtain ⟨Q,hq,p⟩ := h.pairs A (h.cl.sub ah) (size_sub ah) C (sub C hc) cc cd
    obtain ⟨c,cap,bd⟩ := twin_piece unitCost (fun _ _ => le_rfl) co an ca
      (fun _ he => (h.cl.1.1.card3 _ (ah he)).le) ih (sub _ hc) cc cd hq p
    have zero : amount A Q = 0 := sum_eq_zero fun a ha => nil C hc a (hq.1.1 _ ha)
    rw [zero] at bd
    exact ⟨c,cap,by omega⟩
  choose! c hc using piece
  have strict := strict_matching co an ca L c ne
    (fun C hm => ⟨nonempty_of_mem_comps (mem_of_mem_erase hm),sub _ hm⟩)
    (fun _ hm _ hn => disjoint_verts_of_comps (mem_of_mem_erase hm) (mem_of_mem_erase hn))
    (fun C hm => (hc C hm).1.capacity)
  have link : L.biUnion (links A) ⊆ A \ K := by
    intro e he
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
    exact surviving_links A K (mem_biUnion.mpr ⟨C,mem_of_mem_erase hC,he⟩)
  have hd : (L : Set (System α)).PairwiseDisjoint (incidences A) := by
    intro C hC D hD n
    apply disjoint_left.mpr
    intro p hp hp'
    exact disjoint_left.mp (disjoint_verts_of_comps (mem_of_mem_erase hC)
      (mem_of_mem_erase hD) n) (point_mem hp) (point_mem hp')
  have pos : L.biUnion (incidences A) ⊆ positions (A \ K) (sideVerts K S) := by
    intro p hp
    obtain ⟨C,hC,hp⟩ := mem_biUnion.mp hp
    obtain ⟨he,hx⟩ := mem_sigma.mp (component_positions (mem_of_mem_erase hC) hp)
    exact mem_sigma.mpr ⟨he,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_biUnion.mpr
      ⟨C,hC,(mem_inter.mp hx).2⟩⟩⟩
  have bd := card_le_card pos
  rw [card_biUnion hd] at bd
  have le := sum_le_sum (s := L) (fun C hC => (hc _ hC).2)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at le
  have b := Nat.add_le_add (show (∑ x ∈ L, c x) ≤ j + 1 from Nat.le_of_lt_succ (strict.trans_le ((card_le_card link).trans cnt))) bd
  have bb : ((∑ x ∈ L, c x : ℕ) : ℤ) + ((∑ x ∈ L, (incidences A x).card : ℕ) : ℤ) ≤ (j : ℤ) + 1 + (positions (A \ K) (sideVerts K S)).card := by exact_mod_cast b
  have := ne.card_pos
  omega

end JSP621.Score
