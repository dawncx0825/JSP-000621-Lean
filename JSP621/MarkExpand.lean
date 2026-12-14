module
public import JSP621.MarkLabel
public import JSP621.MarkSelect
public import JSP621.CrownMove
public import JSP621.HingeMove

/-! Resolving all collisions for at most three marks. A mark
preserves a designated pair until its own expansion. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {K O M : System α} {X t : Finset α}
  {J : Finset α → Finset α} {h b c : α}

theorem Markable.center (d : Markable K O) (r : Reserved (K \ O) O J)
    (nx : X.card = 3) (hd : Disjoint X (verts K)) (ht : t ∈ K \ O)
    (bc : b ≠ c) (hb : h ≠ b) (hc : h ≠ c) (eq : t = {h,b,c}) (pair : J t = {h,b})
    (ac : ∀ e ∈ O, h ∈ e → c ∉ e) (other : ∀ e ∈ (K \ O).erase t, J e ≠ {h,c}) :
    ∃ L U, Move K O L U X := by
  have sub : t ⊆ verts K := fun _ h => mem_verts_of_mem (mem_sdiff.mp ht).1 h
  obtain ⟨g,hg,row,tip,eh,eb,ec⟩ := Crown.label nx (hd.mono_right (eq ▸ sub)) bc hb hc
  have same := tip.trans eq.symm
  have tm : Crown.T g ∈ K \ O := same.symm ▸ ht
  rw [← row]
  refine ⟨_,_,Crown.move d r hg (by rw [row];exact hd) tm ?_ ?_ ?_⟩
  · rw [eh,eb]
    intro e he m n
    exact (r.2 _ ht).2.2 e he (by rw [pair];exact insert_subset m (singleton_subset_iff.mpr n))
  · rw [eh,ec];exact ac
  rw [same,eh,eb,ec]
  intro e he
  refine ⟨fun h => ?_,other _ he⟩
  exact (mem_erase.mp he).1 (r.1 (mem_of_mem_erase he) ht (h.trans pair.symm))

theorem Markable.next (d : Markable K O) (nx : X.card = 3) (hd : Disjoint X (verts K))
    (non : (K \ O).Nonempty) : ∃ L U, Move K O L U X := by
  obtain ⟨J,r⟩ := d.reserve
  obtain ⟨t,ht,b,c,h,bc,hb,hc,eq,pair,free⟩ :=
    r.select (fun e he => d.triples e (mem_sdiff.mp he).1) d.few non
  have tm := (mem_sdiff.mp ht).1
  have tn := (mem_sdiff.mp ht).2
  by_cases openC : ∀ e ∈ O, h ∈ e → c ∉ e
  · refine d.center r nx hd ht hb.symm bc.symm hc.symm ?_ ?_ ?_ ?_
    · rw [eq];ext p;simp only [mem_insert,mem_singleton];tauto
    · rwa [pair_comm c b]
    · exact fun e he ce h => openC e he h ce
    intro e he p
    rw [pair_comm c h] at p
    exact free (mem_image.mpr ⟨e,mem_of_mem_erase he,p⟩)
  push Not at openC
  obtain ⟨a,ha,haH,haC⟩ := openC
  by_cases openB : ∀ e ∈ K.erase t, h ∈ e → b ∉ e
  · have oe : O ⊆ K.erase t := fun _ h => mem_erase.mpr
      ⟨fun e => tn (e ▸ h),d.sub h⟩
    refine d.center r nx hd ht hc.symm bc hb.symm ?_ pair
      (fun e he m n => openB e (oe he) n m) ?_
    · rw [eq];ext p;simp only [mem_insert,mem_singleton];tauto
    intro e he p
    have m := mem_of_mem_erase he
    have s := (r.2 _ m).1
    rw [p] at s
    exact openB _ (mem_erase.mpr ⟨(mem_erase.mp he).1,(mem_sdiff.mp m).1⟩)
      (s (by simp)) (s (by simp))
  push Not at openB
  obtain ⟨f,hf,fh,fb⟩ := openB
  have sub : ({h,c} : Finset α) ⊆ a := insert_subset haH (singleton_subset_iff.mpr haC)
  have sz := card_sdiff_add_card_eq_card sub
  rw [card_pair hc,d.triples _ (d.sub ha)] at sz
  obtain ⟨u,pu⟩ := card_eq_one.mp (show (a \ {h,c}).card = 1 by omega)
  have u' := mem_sdiff.mp (show u ∈ a \ {h,c} by rw [pu];simp)
  have uh : u ≠ h := fun e => u'.2 (by simp [e])
  have uc : u ≠ c := fun e => u'.2 (by simp [e])
  have ae : a = {h,c,u} := by
    have := sdiff_union_of_subset sub
    rw [pu,singleton_union] at this
    rw [← this];ext p;simp only [mem_insert,mem_singleton];tauto
  have ub : u ≠ b := by
    intro e
    have at' : a = t := by rw [ae,e,eq,pair_comm c b]
    exact tn (at' ▸ ha)
  have sv : ({h,c,b,u} : Finset α) ⊆ verts K := by
    rw [eq] at tm
    exact insert_subset (mem_verts_of_mem tm (by simp)) (insert_subset
      (mem_verts_of_mem tm (by simp)) (insert_subset (mem_verts_of_mem tm (by simp))
        (singleton_subset_iff.mpr (mem_verts_of_mem (d.sub ha) u'.1))))
  obtain ⟨g,hg,row,tip,et,eh,ec,eb⟩ :=
    Hinge.label nx (hd.mono_right sv) bc.symm hc hb uh uc ub
  have same : Hinge.T g = t := by rw [tip,eq,pair_comm c b]
  rw [← row]
  exact ⟨_,_,Hinge.move d r hg (by rw [row];exact hd) (same.symm ▸ ht)
    (by rw [et,← ae];exact ha) (by rw [same,pair,ec,eb,pair_comm c b])
    (mem_of_mem_erase hf) (by rw [same];exact (mem_erase.mp hf).1)
    (by rw [eh];exact fh) (by rw [eb];exact fb)⟩

theorem FirstQ.marked_bound (h : FirstQ M) (d : Markable K O)
    (sm : size K + 5 * (K \ O).card < size M)
    (pool : ∃ V : Finset α, 3 * (K \ O).card ≤ V.card ∧ Disjoint V (verts K)) :
    MarkedBound K O := by
  generalize n : (K \ O).card = k at *
  induction k generalizing K O with
  | zero =>
    exact ordinary_bound h d (by omega) n
  | succ k ih =>
    obtain ⟨V,hv,hd⟩ := pool
    obtain ⟨X,hx,nx⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
    obtain ⟨L,U,w⟩ := d.next nx (hd.mono_left hx) (card_pos.mp (by omega))
    have step := w.step
    have := w.size_eq
    apply w.back
    apply ih w.next (by omega) (by omega)
    refine ⟨V \ X,?_,?_⟩
    · have := card_sdiff_add_card_eq_card hx
      omega
    exact (disjoint_union_right.mpr ⟨sdiff_disjoint,hd.mono_left sdiff_subset⟩).mono_right w.keep

theorem FirstQ.marked (h : FirstQ M) (d : Markable K O)
    (sm : size K + 5 * (K \ O).card < size M)
    (pool : ∃ V : Finset α, 3 * (K \ O).card ≤ V.card ∧ Disjoint V (verts K)) :
    ∃ Q, Family O K Q ∧ (gap K Q ≤ 3 * (K \ O).card + 1 ∨
     gap K Q ≤ 2 * (K \ O).card + 2 ∧ (∀ a ∈ Q, score K a.1 a.2 = 2) ∨
     gap K Q ≤ 2 * (K \ O).card + 4 ∧ Q = ∅) := by
  obtain ⟨Q,hQ,_,p⟩ := h.marked_bound d sm pool
  exact ⟨Q,hQ,p⟩
end JSP621.Score
