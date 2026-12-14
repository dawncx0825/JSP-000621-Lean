module
public import JSP621.TriplePlan

/-! Every inserted edge uses one original arm and one enabling
base edge. These pairs of edges are mutually disjoint. Every extra
incidence inside the three blocks can serve only one choice. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H : System α} {P A : Finset (Occ α)}
  {a b : Occ α} {p : Occ α → α} {x y z : α} {f j : Finset α}

structure Agenda (H : System α) (P A : Finset (Occ α)) (p : Occ α → α) where
  s : Trial H P A p
  own : Finset α → Occ α
  site : Finset α → α
  tip : Finset α → α
  baseEdge : Finset α → Finset α
  valid : ∀ f ∈ tripleArms H A, Pointing H A p f (own f) (site f) (tip f) (baseEdge f)
  lower : ∀ f ∈ tripleArms H A, 2 ≤ (marker A f (tip f)).card

theorem Trial.agenda (s : Trial H P A p) : Nonempty (Agenda H P A p) := by
  obtain ⟨f,hf⟩ := s.st.co.1
  obtain ⟨x,_⟩ := s.st.ha.edges_nonempty _ hf
  have : Nonempty α := ⟨x⟩
  choose! own site tip baseEdge hq using fun f (h : f ∈ tripleArms H A) => s.choose_arm h
  exact ⟨s,own,site,tip,baseEdge,fun _ h => (hq _ h).1,fun _ h => (hq _ h).2⟩

theorem Trial.blocks_inside (s : Trial H P A p) (ha : a ∈ A) :
    a.1 ⊆ H \ outer H A := by
  intro e he
  refine mem_sdiff.mpr ⟨(s.val ha).2.1 he,?_⟩
  intro h
  have ds := ((mem_filter.mp h).2).mono_right (show a.2 ⊆ mid A from
    fun _ hi => mem_biUnion.mpr ⟨a,ha,hi⟩)
  have := (s.val ha).two_inside he
  rw [disjoint_iff_inter_eq_empty.mp ds,card_empty] at this
  omega

namespace Agenda
variable (d : Agenda H P A p)

def mark (f : Finset α) := marker A f (d.tip f)
def requirements := (tripleArms H A).image d.mark
def pool (f : Finset α) := ({f,d.baseEdge f} : System α)
def face (f : Finset α) := insert (d.tip f) f ∩ mid A

theorem defc (hf : f ∈ tripleArms H A) : Defect H H (d.own f) f (d.site f) :=
  (d.valid _ hf).defc

theorem owner (hf : f ∈ tripleArms H A) : d.own f ∈ A := (d.valid _ hf).own

theorem own_inj : Set.InjOn d.own ↑(tripleArms H A) := by
  intro f hf j hj eq
  have dj := d.defc hj
  rw [← eq] at dj
  exact ((d.defc hf).unique dj.extra dj.hit dj.inside).1.symm

theorem pool_sub (hf : f ∈ tripleArms H A) : d.pool f ⊆ H \ outer H A :=
  insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hf).1).1,(mem_sdiff.mp hf).2⟩)
    (singleton_subset_iff.mpr (d.s.blocks_inside (d.owner hf) (d.valid _ hf).onBase))

theorem pool_dis : (tripleArms H A : Set (Finset α)).PairwiseDisjoint d.pool := by
  intro f hf j hj ne
  have nf := (mem_sdiff.mp (mem_sdiff.mp hf).1).2
  have nj := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
  have bf : d.baseEdge f ∈ bases A := mem_biUnion.mpr
    ⟨d.own f,d.owner hf,(d.valid _ hf).onBase⟩
  have bj : d.baseEdge j ∈ bases A := mem_biUnion.mpr
    ⟨d.own j,d.owner hj,(d.valid _ hj).onBase⟩
  have neq : d.own f ≠ d.own j := fun eq => ne (d.own_inj hf hj eq)
  have ds := d.s.base_dis (d.owner hf) (d.owner hj) neq
  apply disjoint_left.mpr
  intro e h h'
  simp only [pool,mem_insert,mem_singleton] at h h'
  rcases h with rfl|rfl
  · exact h'.elim ne (fun e => nf (e ▸ bj))
  exact h'.elim (fun e => nj (e ▸ bf)) (fun e => disjoint_left.mp ds
    (d.valid _ hf).onBase (e ▸ (d.valid _ hj).onBase))

theorem contact {w : α} (hf : f ∈ tripleArms H A) (hx : w ∈ d.face f)
    (ha : a ∈ A) (hw : w ∈ a.2) : ∃ e ∈ d.pool f, e ∈ H \ a.1 ∧ w ∈ e := by
  rcases mem_insert.mp (mem_inter.mp hx).1 with eq|hm
  · subst w
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),
      (d.s.head_contact (d.valid _ hf) ha hw).extra,(d.valid _ hf).inEdge⟩
  exact ⟨_,mem_insert_self _ _,(d.s.contact hf ha hm hw).extra,hm⟩

theorem face_dis : (tripleArms H A : Set (Finset α)).PairwiseDisjoint d.face := by
  intro f hf j hj ne
  apply disjoint_left.mpr
  intro w hx hy
  obtain ⟨a,ha,hw⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  obtain ⟨e,he,ne',we⟩ := d.contact hf hx ha hw
  obtain ⟨i,hi,ni,wi⟩ := d.contact hj hy ha hw
  have dd := (d.s.val ha).of_contact (d.s.pos ha) ne' we hw
  exact disjoint_left.mp (d.pool_dis hf hj ne) he ((dd.unique ni wi hw).1 ▸ hi)

theorem count (hf : f ∈ tripleArms H A) : (d.mark f).card + (d.face f).card = 4 := by
  have n := disjoint_right.mp ((d.defc hf).avoids_ends d.s.st.cr d.s.st.ha.edges_nonempty)
    (d.valid _ hf).atEnd
  rw [mark,marker,face,card_sdiff_add_card_inter,card_insert_of_notMem n,
    d.s.st.ha.1.card3 _ (mem_sdiff.mp (d.defc hf).extra).1]

theorem three (hf : f ∈ tripleArms H A) : (d.mark f).card ≤ 3 := by
  have pos := card_pos.mpr (show (d.face f).Nonempty from ⟨d.site f,mem_inter.mpr
    ⟨mem_insert_of_mem (d.defc hf).hit,mem_biUnion.mpr
      ⟨_,d.owner hf,(d.defc hf).inside⟩⟩⟩)
  have := d.count hf
  omega

theorem inside (hf : f ∈ tripleArms H A) : d.mark f ⊆ verts H \ mid A := by
  intro w hw
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨?_,hn⟩
  rcases mem_insert.mp hm with eq|hm
  · exact mem_verts_of_mem ((d.defc hf).valid.2.1 (d.valid _ hf).onBase)
      (eq ▸ (d.valid _ hf).inEdge)
  exact mem_verts_of_mem (mem_sdiff.mp (d.defc hf).extra).1 hm

theorem cost :
    (tripleArms H A).card + ((tripleArms H A).filter fun f => (d.mark f).card = 2).card + amount H A ≤ 6 := by
  let D := fun a : Occ α => positions (H \ a.1) a.2
  let pts := fun a : Occ α => (D a).image (fun i : Position α => i.2)
  have sub : (tripleArms H A).biUnion d.face ⊆ A.biUnion pts := by
    intro w hw
    obtain ⟨f,hf,hm⟩ := mem_biUnion.mp hw
    obtain ⟨a,ha,hw⟩ := mem_biUnion.mp (mem_inter.mp hm).2
    obtain ⟨e,_,ne,we⟩ := d.contact hf hm ha hw
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨⟨e,w⟩,mem_sigma.mpr ⟨ne,mem_inter.mpr ⟨we,hw⟩⟩,rfl⟩⟩
  have lo := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (show ∀ a ∈ A, (pts a).card ≤ (D a).card from fun _ _ => card_image_le))
  rw [card_biUnion d.face_dis] at lo
  have ub : (∑ a ∈ A, (D a).card) + amount H A ≤ 6 := by
    unfold amount total
    rw [← sum_add_distrib]
    have cap : ∀ a ∈ A, (D a).card + score H a.1 a.2 ≤ 2 := by
      intro a ha
      have := d.s.pos ha
      unfold score at *
      unfold D
      omega
    simpa [d.s.three] using sum_le_sum cap
  have each : ∀ e ∈ tripleArms H A, 1 + (if (d.mark e).card = 2 then 1 else 0 : ℕ) ≤
      (d.face e).card := by
    intro e he
    have := d.count he
    have := d.three he
    split <;> omega
  have hi := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at hi
  omega

end Agenda
end JSP621.Score
