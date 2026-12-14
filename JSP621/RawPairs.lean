module
public import JSP621.RawBudget
public import JSP621.RawPiece

/-! Two defective prescriptions at nonnegative excess, with no
induction on changed systems. Both extra edges keep their original
labels. All recursive calls are to strictly smaller edge families. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H O : System α} {P : Finset (Occ α)}

theorem Step.raw_pairs (h : Step H O P) (pos : 0 ≤ gap H P) :
    DefectivePairs H P Prod.fst Prod.snd := by
  classical
  induction H using Finset.strongInductionOn generalizing P with
  | _ H ih =>
    have ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing O C Q ∧
        (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd) := by
      intro C sc cc co
      obtain ⟨Q,hq⟩ := exists_maximizing O C
      refine ⟨Q,hq,fun he => ih C sc ⟨h.ha.mono sc.1,co,cc,?_,hq⟩ ?_⟩
      · exact fun D ds => h.ih D (lt_trans ds sc)
      unfold gap
      omega
    have hn := h.ha.edges_nonempty
    have h3 := h.ha.1.card3
    have nn := (nonnegative_iff h.hp).mpr pos
    by_contra no
    obtain ⟨a,_,b,_,f,j,u,v,x,y,p,q,s,r⟩ := defective_replacement unitCost
      (fun _ _ => le_rfl) h.co hn h.cr (fun e he => (h3 e he).le) h.ih nn h.hp.1 no
    let M := replaceTwo H a b f j
    have mh : M ⊂ H := r.raw_sub s h3
    obtain ⟨K,hk,ht,ck⟩ := reduce_critical (h.ha.mono mh.1).edges_nonempty
    have kn := (h.ha.mono (hk.trans mh.1)).edges_nonempty
    obtain ⟨ha,hb⟩ := r.raw_essential s h3 hk ht
    choose! Q c hQ using fun C (hm : C ∈ comps K) => raw_piece h s r ip hk ck ha hb hm
    have budget := raw_budget s r h3 h.co hn h.cr hk ht ck ha hb c
      (fun C hm => (hQ C hm).2.1) (fun C hm => (hQ C hm).2.2.1)
    have cnt := raw_total s r h3 hk ha hb
    have tr := raw_restore_join s r h3 hk ha hb h.hp Q (fun C hm => (hQ C hm).1)
    have sum := sum_le_sum (s := comps K) (fun C hm => (hQ C hm).2.2.2)
    rw [sum_add_distrib,← mul_sum,value_sum _ kn,← sum_filter,sum_const,nsmul_eq_mul,
      mul_one,sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum] at sum
    have gain : value unitCost H + 3 ≤ value unitCost M := r.raw_gain s h3
    have sub : exterior H a b ⊆ M := (subset_insert _ _).trans (subset_insert _ _)
    have lower := mark_reduction_gain unitCost (fun _ _ => le_rfl) hk ht sub
    unfold gap excess at pos
    omega

theorem Step.pairs (h : Step H H P) : PairOK H := by
  intro C sc cc co
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have st : Step C H Q :=
    ⟨h.ha.mono sc.1,co,cc,fun D ds => h.ih D (lt_trans ds sc),hq⟩
  exact ⟨Q,hq,fun he => st.raw_pairs (by unfold gap; omega)⟩

theorem FirstQ.pairs (h : FirstQ H) : PriorPairs H := by
  intro M cl le C sc cc co
  obtain ⟨Q,hq⟩ := exists_maximizing M C
  have st : Step C M Q := by
    refine ⟨cl.1.mono sc.1,co,cc,?_,hq⟩
    intro D sd cr cd
    exact (ClassRestriction (sd.1.trans sc.1)).mpr
      (h.smaller D (cl.sub (sd.1.trans sc.1))
        ((size_strict sd).trans ((size_strict sc).trans_le le)) D (Subset.refl D) cr cd)
  exact ⟨Q,hq,fun he => st.raw_pairs (by unfold gap; omega)⟩

theorem FirstQ.three_contacts (h : FirstQ H) (z : Blank H) : Robust H :=
  h.no_double z h.pairs

end JSP621.Score
