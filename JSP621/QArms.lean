module
public import JSP621.CopyCubic
public import JSP621.RimSavings

/-! From a hypothetical Q to the partition of its rim by the exterior
arms. Each rim vertex has a unique arm, and each center has none. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A H G : System α} {T : Finset α}
  {g : ℕ → α} {i : ℕ} {e : Finset α}

structure QArms (N A : System α) (g : ℕ → α) : Prop where
  label : Label six A g
  sub : A ⊆ N
  lin : IsL3 N
  cub : ∀ x ∈ verts A, deg N x = 3
  high : ∀ i ∈ rim, ¬ NearLow N (g i)

namespace QArms

theorem inj (q : QArms N A g) : Set.InjOn g ↑eight := by
  rw [show eight = verts six by decide]
  exact q.label.inj

theorem point (q : QArms N A g) (hi : i ∈ rim) : g i ∈ verts A ∧ deg A (g i) = 2 :=
  q.label.rim_two (by simp) hi

theorem arm_deg (q : QArms N A g) (hi : i ∈ rim) : deg (N \ A) (g i) = 1 := by
  have := split_degree q.sub (g i)
  obtain ⟨v,d⟩ := q.point hi
  have := q.cub _ v
  omega

theorem on_rim (q : QArms N A g) (he : e ∈ N \ A) :
    traceOn g e ⊆ rim := by
  intro i hi
  obtain ⟨iv,ie⟩ := mem_filter.mp hi
  have h : i ∈ verts six := (show eight = verts six by decide) ▸ iv
  have := q.cub _ (q.label.vertex h)
  have := split_degree q.sub (g i)
  have := one_le_deg (mem_verts_of_mem he ie)
  exact q.label.rim_of_two (by simp) h (by omega)

def parts (N A : System α) (g : ℕ → α) : System ℕ :=
  ((N \ A).image (traceOn g)).erase ∅

theorem arm (q : QArms N A g) (hi : i ∈ rim) : ∃! e, e ∈ N \ A ∧ g i ∈ e := by
  have h := q.arm_deg hi
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < deg (N \ A) (g i) by omega)
  exact ⟨e,mem_filter.mp he,fun r hr => card_le_one_iff.mp h.le (mem_filter.mpr hr) he⟩

theorem partition (q : QArms N A g) : RimPartition (parts N A g) := by
  constructor
  · intro P hp
    obtain ⟨ne,hp⟩ := mem_erase.mp hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    refine ⟨ne_empty_iff_nonempty.mp ne,q.on_rim he,?_⟩
    intro r hr
    obtain ⟨en,ea⟩ := mem_sdiff.mp he
    have one := q.lin.linear _ en _ (q.sub (q.label.edge hr)) (fun eq => ea (eq.symm ▸ q.label.edge hr))
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,ir⟩ := mem_inter.mp hi
    obtain ⟨hj,jr⟩ := mem_inter.mp hj
    exact q.inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (card_le_one_iff.mp one
      (mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_image_of_mem _ ir⟩)
      (mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image_of_mem _ jr⟩))
  · intro i hi
    obtain ⟨e,⟨he,ie⟩,_⟩ := q.arm hi
    have hit : i ∈ traceOn g e := mem_filter.mpr ⟨(show rim ⊆ eight by decide) hi,ie⟩
    exact ⟨_,mem_erase.mpr ⟨ne_empty_of_mem hit,mem_image_of_mem _ he⟩,hit⟩
  intro P hp R hr0 i ip ir
  obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_of_mem_erase hp)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_of_mem_erase hr0)
  have eq := (q.arm (q.on_rim he ip)).unique ⟨he,(mem_filter.mp ip).2⟩ ⟨hr,(mem_filter.mp ir).2⟩
  exact congrArg (traceOn g) eq

theorem traces (q : QArms N A g) (he : e ∈ N) (ne : (traceOn g e).Nonempty) :
    traceOn g e ∈ six ∪ parts N A g := by
  by_cases ea : e ∈ A
  · rw [← q.label.eq] at ea
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ea
    rw [trace_image q.inj ((show ∀ r ∈ six, r ⊆ eight by decide +kernel) _ hr)]
    exact mem_union_left _ hr
  exact mem_union_right _ (mem_erase.mpr ⟨ne.ne_empty,mem_image_of_mem _ (mem_sdiff.mpr ⟨he,ea⟩)⟩)

theorem single (q : QArms N A g) (gap : ∀ D ⊆ N, D.Nonempty → D.card + 1 ≤ (verts D).card)
    (savings : PrescribedSavings N g) (he : e ∈ N \ A) : (traceOn g e).card ≤ 1 := by
  let W := N.filter fun E => E ⊆ eight.image g ∧ E.card = 3
  have bound : W.card < 8 := by
    rcases W.eq_empty_or_nonempty with none|many
    · simp [none]
    have sub : verts W ⊆ eight.image g := by
      intro v hv
      obtain ⟨r,hr,vr⟩ := in_verts_iff.mp hv
      exact (mem_filter.mp hr).2.1 vr
    have le := (gap W (filter_subset _ _) many).trans ((card_le_card sub).trans card_image_le)
    rw [show eight.card = 8 by decide] at le
    exact le
  rcases (traceOn g e).eq_empty_or_nonempty with none|many
  · simp [none]
  have repr : ∀ P ∈ parts N A g, ∃ E ∈ N, traceOn g E = P := by
    intro P hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_of_mem_erase hp)
    exact ⟨r,(mem_sdiff.mp hr).1,rfl⟩
  exact (single_arms q.inj q.partition (fun _ hr => q.sub (q.label.edge hr)) repr
    (fun _ hr => q.traces hr) savings (fun _ h => (q.lin.card3 _ h).le) bound _
    (mem_erase.mpr ⟨many.ne_empty,mem_image_of_mem _ he⟩)).le

end QArms

theorem Label.arms (l : Label six A g) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G) :
    QArms (insert T G) A g := by
  have a : Copy A := ⟨six,by simp,g,l⟩
  have ok := a.Q_essential d first rob sa (l.card.symm.trans (by decide))
  have cub := a.cubic d first rob (l.Q_proper d sa) ok
  refine ⟨l,sa,d.linear,cub,?_⟩
  intro i hi
  obtain ⟨v,two⟩ := l.rim_two (by simp) hi
  exact a.no_near_low d first rob sa ok v two (cub _ v)

theorem Label.savings (l : Label six A g) (d : TerminalTriple H G T)
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G) :
    PrescribedSavings (insert T G) g := by
  have a : Copy A := ⟨six,by simp,g,l⟩
  have ok := a.Q_essential d first rob sa (l.card.symm.trans (by decide))
  have cub := a.cubic d first rob (l.Q_proper d sa) ok
  intro e he i hi no
  obtain ⟨v,two⟩ := l.rim_two (by simp) hi
  obtain ⟨_,drop,cr,_⟩ := a.rim_compatible d first j rob sa ok v two (cub _ v)
  have old := mem_del_of_not_mem he no
  have small := cr e old
  obtain ⟨R,hr,_⟩ := exists_tauSet (E:=(del (insert T G) {g i}).erase e)
    (fun _ h => (ok _ v).1.edges_nonempty _ (mem_of_mem_erase h))
  refine ⟨insert (g i) R,mem_insert_self _ _,?_,?_⟩
  · have := card_insert_le (g i) R
    have := hr.2
    omega
  intro r hr'
  obtain ⟨ne,rn⟩ := mem_erase.mp hr'
  by_cases hit : g i ∈ r
  · exact ⟨g i,mem_inter.mpr ⟨hit,mem_insert_self _ _⟩⟩
  exact isTransversal_mono (subset_insert _ _) hr.1 r (mem_erase.mpr ⟨ne,mem_del_of_not_mem rn hit⟩)

structure SingleArms (N A : System α) (g : ℕ → α) : Prop extends QArms N A g where
  one : ∀ e ∈ N \ A, (traceOn g e).card ≤ 1
  pieces : ∀ i ∈ rim, Critical (del N {g i}) ∧ Connected (del N {g i})

theorem Label.single_arms (l : Label six A g) (d : TerminalTriple H G T)
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G) :
    SingleArms (insert T G) A g := by
  have q := l.arms d first rob sa
  have a : Copy A := ⟨six,by simp,g,l⟩
  have ok := a.Q_essential d first rob sa (l.card.symm.trans (by decide))
  refine ⟨q,fun _ he => q.single (fun _ s => d.gap s) (l.savings d first j rob sa) he,?_⟩
  intro i hi
  obtain ⟨v,two⟩ := q.point hi
  obtain ⟨_,_,cr,co,_⟩ := a.rim_compatible d first j rob sa ok v two (q.cub _ v)
  exact ⟨cr,co⟩

end JSP621.Score
