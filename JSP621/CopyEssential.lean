module
public import JSP621.CopyOverlap

/-! The only possible obstruction to essentiality on a copy is a
second obstruction meeting it in precisely the distinguished row. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A B C : System α} {T : Finset α} {v : α}

theorem Copy.circuit_overlap (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (c : Circuit (insert T G) C) (ns : ¬ A ⊆ C) :
    A ∩ C = {T} ∧ verts A ∩ verts C = T ∧ A.card = 5 ∧
      ∀ v ∈ T, deg A v = 2 ∧ deg C v = 2 ∧ deg (insert T G) v = 3 := by
  have ta := a.anchor_mem d sa
  have tc := c.contains d
  have eq := (a.cross_gap d sa c.sub tc (c.exact_gap d)).resolve_left ns
  have pts : verts A ∩ verts C = T := by
    symm
    refine eq_of_subset_of_card_le (fun _ h => mem_inter.mpr
      ⟨mem_verts_of_mem ta h,mem_verts_of_mem tc h⟩) ?_
    have g := d.gap (union_subset sa c.sub) ⟨T,mem_union_left _ ta⟩
    rw [verts_union] at g
    have := a.gap
    have := c.exact_gap d
    have := card_union_add_card_inter (verts A) (verts C)
    have eqn := card_union_add_card_inter A C
    rw [eq,card_singleton] at eqn
    rw [d.linear.card3 _ (sa ta)]
    omega
  have each : ∀ v ∈ T, deg A v = 2 ∧ deg C v = 2 ∧ deg (insert T G) v = 3 := by
    intro v hv
    have count : deg (A ∪ C) v + deg (A ∩ C) v = deg A v + deg C v := by
      unfold deg
      rw [filter_union,filter_inter_distrib]
      exact card_union_add_card_inter _ _
    rw [eq,show deg {T} v = 1 by
      unfold deg
      rw [filter_true_of_mem (by simpa using hv),card_singleton]] at count
    have := E757.deg_mono (union_subset sa c.sub) v
    have := d.subcubic_on first rob v hv
    have := a.low v (mem_verts_of_mem ta hv)
    have := c.min_deg d.linear (mem_verts_of_mem tc hv)
    omega
  refine ⟨eq,pts,a.count.resolve_right ?_,each⟩
  intro six
  obtain ⟨v,hv,hi⟩ := a.hub six ta
  have := each _ hv
  omega

theorem Copy.split (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G) :
    (∀ v ∈ verts A, ClassQ (del (insert T G) {v})) ∨
      (A.card = 5 ∧ ∃ D ⊆ insert T G, (Copy D ∨ Circuit (insert T G) D) ∧
      A ∩ D = {T} ∧ verts A ∩ verts D = T ∧
      ∀ v ∈ T, deg A v = 2 ∧ deg D v = 2 ∧ deg (insert T G) v = 3) := by
  apply or_iff_not_imp_left.mpr
  intro fail
  push Not at fail
  obtain ⟨v,hv,bad⟩ := fail
  have sub := del_subset (insert T G) {v}
  have no : ¬ A ⊆ del (insert T G) {v} := fun s =>
    disjoint_left.mp (disjoint_verts_del _ _) (verts_mono s hv) (mem_singleton_self _)
  by_cases sp : Sparse (del (insert T G) {v})
  · have hl : IsL3 (del (insert T G) {v}) := ⟨fun _ he => d.linear.card3 _ (sub he),
      fun _ he _ hf => d.linear.linear _ (sub he) _ (sub hf)⟩
    obtain ⟨B,s,b⟩ := copy_of_bad (N:=del (insert T G) {v})
      (fun h => bad ⟨⟨hl,h.1⟩,sp,h.2⟩)
    obtain ⟨e,p,n,_,deg⟩ := a.overlap b d first rob sa (s.trans sub)
      (fun eq => no (eq.symm ▸ s))
    exact ⟨n,B,s.trans sub,Or.inl b,e,p,deg⟩
  obtain ⟨C,c⟩ := exists_circuit sp
  have cn : Circuit (insert T G) C := ⟨c.sub.trans sub,c.ne,c.bad,c.minimal⟩
  obtain ⟨e,p,n,deg⟩ := a.circuit_overlap d first rob sa cn (fun s => no (s.trans c.sub))
  exact ⟨n,C,cn.sub,Or.inr cn,e,p,deg⟩

theorem Copy.Q_essential (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (six : A.card = 6) : ∀ v ∈ verts A, ClassQ (del (insert T G) {v}) :=
  (a.split d first rob sa).resolve_right (fun h => by have := h.1;omega)

theorem Copy.at_most_two (a : Copy A) (b : Copy B) (c : Copy C)
    (d : TerminalTriple H G T) (first : FirstQ H) (rob : Robust (insert T G))
    (sa : A ⊆ insert T G) (sb : B ⊆ insert T G) (sc : C ⊆ insert T G)
    (ne : A ≠ B) : C = A ∨ C = B := by
  by_contra! no
  have ab := a.overlap b d first rob sa sb ne
  have ca := c.overlap a d first rob sc sa no.1
  have cb := c.overlap b d first rob sc sb no.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by rw [d.linear.card3 _ (sa (a.anchor_mem d sa))];decide)
  have count : ∀ X Y : System α, deg (X ∪ Y) v + deg (X ∩ Y) v = deg X v + deg Y v := by
    intro X Y
    unfold deg
    rw [filter_union,filter_inter_distrib]
    exact card_union_add_card_inter _ _
  have t1 : deg {T} v = 1 := by
    unfold deg
    rw [filter_true_of_mem (by simpa using hv),card_singleton]
  have left := count A B
  have right := count C (A ∪ B)
  rw [ab.1,t1] at left
  rw [inter_union_distrib_left,ca.1,cb.1,union_self,t1] at right
  have := E757.deg_mono (union_subset sc (union_subset sa sb)) v
  have := ab.2.2.2.2 v hv
  have := ca.2.2.2.2 v hv
  omega

end JSP621.Score
