module
public import JSP621.ColumnCrown

/-! Numerical bound under centered expansion of the marked arm.
A padded pair supplies a protected leaf. Without one the sole
exception has at most nine incidences at the four other terminals. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α]

def PivotResult (C : System α) (T V F : Finset α) (z : α) : Prop :=
  (∃ Q, Family (columnBase C T V F) C Q ∧ gap C Q ≤ 4) ∨
  F ∉ C ∧ value unitCost C ≤ 3 ∧
    ∀ Y ⊆ verts C, Y.card = 4 → z ∉ Y → 2 ≤ deg C z → ∑ x ∈ Y, deg C x ≤ 9
end JSP621.Score

namespace JSP621.Crown
open E757 PA757 Finset Packing Score
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {H G : System α} {V F : Finset α}
local notation "L" => swap g G
local notation "K" => old g G

theorem pivot (first : FirstQ H) (hg : Function.Injective g) (hd : Disjoint (row g) (verts K))
    (nt : T g ∉ G) (hc : ClassQ G) (cr : Critical K) (co : Connected K)
    (nab : ∀ e ∈ G, g 3 ∈ e → g 4 ∉ e) (nac : ∀ e ∈ G, g 3 ∈ e → g 5 ∉ e)
    (zv : g 3 ∈ V) (low : ∀ x ∈ V, x ≠ g 3 → deg G x ≤ 2)
    (sm : size K + 5 < size H) (nf : F ≠ T g) (leaf : F ∈ K → ∃ t ∈ F, deg K t = 1) :
    PivotResult K (T g) V F (g 3) := by
  have gs : G ⊆ K := subset_insert _ _
  have fresh := hd.mono_right (verts_mono gs)
  have cl := closed hg fresh hc nab nac
  have hn := hc.1.edges_nonempty
  have cc := critical hg fresh hn nt cr
  have lc := connected nt co
  have ⟨sz,val⟩ := counts hg fresh hn nt cr
  have sm' : size L < size H := sz.trans_lt sm
  have h3 : ∀ e ∈ L, e.card ≤ 3 := fun _ h => (cl.1.1.card3 _ h).le
  have trap := fun {a} (va : Valid L L a) (full : score L a.1 a.2 = 2)
      (bad : ¬ a.1 ⊆ G.erase V) =>
    trapped hg fresh h3 va (column_touch hg fresh cl zv low va (by omega) bad).1 full lc (Subset.refl G)
  have unique : ∀ a, Valid L L a → 0 < score L a.1 a.2 → ¬a.1 ⊆ G.erase V →
      ∀ b, Valid L L b → 0 < score L b.1 b.2 → ¬b.1 ⊆ G.erase V → ¬ Disjoint a.2 b.2 :=
    fun _ va sa ba _ vb sb bb => not_disjoint_iff.mpr ⟨g 3,
      (column_touch hg fresh cl zv low va sa ba).2,(column_touch hg fresh cl zv low vb sb bb).2⟩
  have old : ∀ a, Valid L L a → a.1 ⊆ G.erase V → score L a.1 a.2 ≤ score K a.1 a.2 :=
    fun _ _ h => column_old hg fresh nt (h.trans (erase_subset _ _))
  have base : columnBase K (T g) V F = (G.erase V).erase F := by
    rw [columnBase,Crown.old,erase_insert nt]
  by_cases fk : F ∈ K
  · obtain ⟨t,tf,dt⟩ := leaf fk
    have fg := (mem_insert.mp fk).resolve_left nf
    have tout : t ∉ T g := fun ht => nf (card_le_one.mp dt.le _
      (mem_filter.mpr ⟨fk,tf⟩) _ (mem_filter.mpr ⟨mem_insert_self _ _,ht⟩))
    have tv : t ∉ verts (R g) := by
      rw [support,mem_union]
      exact not_or.mpr ⟨disjoint_right.mp hd (mem_verts_of_mem fk tf),tout⟩
    have fl : F ∈ L := mem_union_right _ fg
    have dl : deg L t = 1 := by
      have le : (L).filter (t ∈ ·) ⊆ (K).filter (t ∈ ·) := by
        intro e he
        obtain ⟨he,te⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨gs ((mem_union.mp he).resolve_left
          (fun hr => tv (mem_verts_of_mem hr te))),te⟩
      exact le_antisymm ((card_le_card le).trans dt.le) (one_le_deg (mem_verts_of_mem fl tf))
    obtain ⟨Q,hq,le⟩ := first.leaf_keep cl sm' cc lc fl tf dl (Subset.refl (G.erase V))
      ((erase_subset _ _).trans gs) old
      (fun _ va full bad => (trap va full bad).2.1 fg) unique
    left
    rw [base]
    exact ⟨Q,hq,by unfold gap excess;omega⟩
  have out : F ∉ G.erase V := fun fe => fk (gs (mem_of_mem_erase fe))
  rw [erase_eq_of_notMem out] at base
  obtain ⟨P,hp⟩ := exists_maximizing L L
  obtain ⟨alt,tie⟩ := first.smaller L cl sm' L (Subset.refl _) cc lc P hp
  have bound := alt.resolve_right fun a => neLeaf hg fresh hn nt cr a.2.2
  by_cases full : ∃ a ∈ P, score L a.1 a.2 = 2 ∧ ¬ a.1 ⊆ G.erase V
  · right
    obtain ⟨a,ha,sa,ba⟩ := full
    have va := hp.1.1 a ha
    have all := (trap va sa ba).2.2
    have one : P ⊆ {a} := fun b hb => mem_singleton.mpr (by
      by_contra ne
      exact all b (hp.1.1 b hb) (hp.1.2 ha hb (Ne.symm ne)))
    have := (card_le_card one).trans (card_singleton _).le
    have : amount L P ≤ 2 * P.card := total_le_twice _ _ _ _
    refine ⟨fk,by unfold excess at bound;omega,fun _ ys ny zy high =>
      column_full hg fresh nt cl lc va sa (column_touch hg fresh cl zv low va
        (hp.2.1 a ha) ba).1 high ys ny zy⟩
  left
  let Q := P.filter fun a => a.1 ⊆ G.erase V
  have qp : Q ⊆ P := filter_subset _ _
  have bad : ∀ a ∈ P \ Q, ¬ a.1 ⊆ G.erase V := fun _ ha h =>
    (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have size : (P \ Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have ap := (mem_sdiff.mp ha).1
    have bp := (mem_sdiff.mp hb).1
    by_contra ne
    exact unique a (hp.1.1 a ap) (hp.2.1 a ap) (bad a ha)
      b (hp.1.1 b bp) (hp.2.1 b bp) (bad b hb) (hp.1.2 ap bp ne)
  have loss : amount L (P \ Q) ≤ 1 := by
    have le : ∑ a ∈ P \ Q, score L a.1 a.2 ≤ ∑ _ ∈ P \ Q, 1 := by
      refine sum_le_sum fun a ha => ?_
      have ne : score L a.1 a.2 ≠ 2 := fun eq =>
        full ⟨a,(mem_sdiff.mp ha).1,eq,bad a ha⟩
      unfold score at ne ⊢
      omega
    rw [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans size
  have add : amount L (P \ Q) + amount L Q = amount L P := sum_sdiff qp
  have le : amount L Q ≤ amount K Q := sum_le_sum fun _ h =>
    old _ (hp.1.1 _ (qp h)) (mem_filter.mp h).2
  rw [base]
  refine ⟨Q,⟨fun a ha => ?_,fun _ ha _ hb => hp.1.2 (qp ha) (qp hb)⟩,?_⟩
  · have s := (mem_filter.mp ha).2
    exact ⟨s,(s.trans (erase_subset _ _)).trans gs,(hp.1.1 a (qp ha)).2.2⟩
  unfold gap excess
  by_cases eq : excess (value unitCost L) (amount L P) = 2
  · have empty : P \ Q = ∅ := eq_empty_of_forall_notMem fun a ha =>
      full ⟨a,(mem_sdiff.mp ha).1,tie eq a (mem_sdiff.mp ha).1,bad a ha⟩
    have zero : amount L (P \ Q) = 0 := by simp [empty,amount,total]
    unfold excess at eq
    omega
  unfold excess at bound eq
  omega

end JSP621.Crown

namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C : System α} {z : α} {T V F : Finset α}

theorem FirstQ.pivot (first : FirstQ H) (tc : T ∈ C) (nt : T.card = 3) (zt : z ∈ T)
    (cl : ClassQ (C.erase T)) (cr : Critical C) (co : Connected C)
    (lin : ∀ e ∈ C, e ≠ T → (e ∩ T).card ≤ 1)
    (zv : z ∈ V) (low : ∀ x ∈ V, x ≠ z → deg C x ≤ 2)
    (sm : size C + 5 < size H) (pool : ∃ U : Finset α, 3 ≤ U.card ∧ Disjoint U (verts C))
    (nf : F ≠ T) (leaf : F ∈ C → ∃ t ∈ F, deg C t = 1) :
    PivotResult C T V F z := by
  obtain ⟨U,nu,dis⟩ := pool
  obtain ⟨X,xu,nx⟩ := exists_subset_card_eq nu
  have ds := dis.mono_left xu
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (T.erase z).card = 2 by
    rw [card_erase_of_mem zt,nt])
  have te : T = {z,b,c} := by rw [←eq,insert_erase zt]
  have bt : b ∈ T := by rw [te];simp
  have ct : c ∈ T := by rw [te];simp
  have zb : z ≠ b := (mem_erase.mp (show b ∈ T.erase z by rw [eq];simp)).1.symm
  have zc : z ≠ c := (mem_erase.mp (show c ∈ T.erase z by rw [eq];simp)).1.symm
  have dx : Disjoint X {z,b,c} := te ▸ ds.mono_right (show T ⊆ verts C from
    fun _ h => mem_verts_of_mem tc h)
  obtain ⟨g,hg,hx,ht,hz,hb,hc⟩ := Crown.label nx dx bc zb zc
  have tg := ht.trans te.symm
  have ok : Crown.old g (C.erase T) = C := by rw [Crown.old,tg,insert_erase tc]
  have old : ∀ y ∈ T, z ≠ y → ∀ e ∈ C.erase T, z ∈ e → y ∉ e := by
    intro y yt zy e he ze ye
    exact zy (card_le_one.mp (lin _ (mem_of_mem_erase he) (mem_erase.mp he).1)
      _ (mem_inter.mpr ⟨ze,zt⟩) _ (mem_inter.mpr ⟨ye,yt⟩))
  have v := Crown.pivot (G := C.erase T) (V := V) (F := F) first hg
    (by rwa [ok,hx]) (by rw [tg];exact notMem_erase _ _) cl (by rwa [ok]) (by rwa [ok])
    (by rw [hz,hb]; exact old b bt zb) (by rw [hz,hc];exact old c ct zc)
    (by rwa [hz]) (fun _ h ne => (E757.deg_mono (erase_subset _ _) _).trans
      (low _ h (by rwa [hz] at ne))) (by rwa [ok]) (by rwa [tg]) (by rwa [ok])
  rwa [ok,tg,hz] at v

end JSP621.Score
