module
public import JSP621.CopyCircuit
public import JSP621.EssentialClean

/-! Section 10.1. The union of two distinct copies cannot have gap one.
Only two copies of F sharing their anchor row and no other vertex can
occur. All ambient hypotheses come from the terminal triple and its
contact bound. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G N A B C : System α} {T : Finset α} {v : α}

theorem Circuit.erase_sparse (c : Circuit (insert T G) C) (d : TerminalTriple H G T)
    (hv : v ∈ verts C) : Sparse (del (insert T G) {v}) := by
  by_contra bad
  obtain ⟨R,r⟩ := exists_circuit bad
  have r' : Circuit (insert T G) R := ⟨r.sub.trans (del_subset _ _),r.ne,r.bad,r.minimal⟩
  rw [d.circuit_unique c r'] at hv
  exact disjoint_left.mp (disjoint_verts_del _ _) (verts_mono r.sub hv) (mem_singleton_self _)

theorem TerminalTriple.subcubic_on (d : TerminalTriple H G T) (first : FirstQ H)
    (rob : Robust (insert T G)) (x : α) (hx : x ∈ T) : deg (insert T G) x ≤ 3 :=
  (d.host first rob (d.erase hx)).subcubic (mem_verts_of_mem (mem_insert_self _ _) hx)

private theorem lin_sub (hl : IsL3 N) (s : A ⊆ N) : IsL3 A :=
  ⟨fun _ he => hl.card3 _ (s he),fun _ he _ hf => hl.linear _ (s he) _ (s hf)⟩

theorem Circuit.avoid (c : Circuit (insert T G) C) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (high : ∃ x ∈ T, 3 ≤ deg C x)
    (hv : v ∈ verts C) (big : 4 ≤ deg (insert T G) v) :
    ∃ W ⊆ del C {v}, Copy W := by
  have bad : ¬ ClassQ (del (insert T G) {v}) := fun ok =>
    big.not_gt (Nat.lt_succ_of_le ((d.host first rob ok).subcubic (verts_mono c.sub hv)))
  have fail : ¬ (F7Free (del (insert T G) {v}) ∧ QFree (del (insert T G) {v})) :=
    fun h => bad ⟨⟨lin_sub d.linear (del_subset _ _),h.1⟩,c.erase_sparse d hv,h.2⟩
  obtain ⟨W,sw,w⟩ := copy_of_bad fail
  have sc := w.all_inside d (sw.trans (del_subset _ _)) c.sub (c.contains d) (c.exact_gap d)
    (d.subcubic_on first rob) high
  exact ⟨W,fun _ he => mem_filter.mpr ⟨sc he,(mem_filter.mp (sw he)).2⟩,w⟩

theorem Copy.no_join (a : Copy A) (b : Copy B) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (sb : B ⊆ insert T G) (ne : A ≠ B)
    (gap : (verts (A ∪ B)).card = (A ∪ B).card + 1) : False := by
  have c := a.join_circuit b d sa sb gap
  have hl := lin_sub d.linear c.sub
  have ta := a.anchor_mem d sa
  have tb := b.anchor_mem d sb
  have high := a.shared_high b ta tb ne hl
  have avoid := fun v hv => c.avoid d first rob high (v:=v) hv
  have localAvoid : ∀ v, 4 ≤ deg (A ∪ B) v → ∃ W ⊆ del (A ∪ B) {v}, Copy W := by
    intro v hv
    exact avoid v (mem_verts_of_deg_pos (by omega)) (hv.trans (E757.deg_mono c.sub _))
  have low : ∀ x ∈ T, deg (A ∪ B) x ≤ 3 :=
    fun x hx => (E757.deg_mono c.sub _).trans (d.subcubic_on first rob x hx)
  have ok : ClassQ ((A ∪ B).erase T) := d.old.sub fun _ he =>
    (mem_insert.mp (c.sub (mem_of_mem_erase he))).resolve_left (mem_erase.mp he).1
  have label : ∃ f : ℕ → α, Label K (A ∪ B) f := by
    rcases le_total B.card A.card with le|ge
    · exact a.join_K b ta tb hl low gap localAvoid le ok
    rw [union_comm] at hl low gap localAvoid ok ⊢
    exact b.join_K a tb ta hl low gap localAvoid ge ok
  obtain ⟨_,l⟩ := label
  exact l.not_K c.sub avoid d.linear d.crit

theorem Copy.no_subset (a : Copy A) (b : Copy B) (ne : A ≠ B) : ¬ A ⊆ B := by
  intro s
  have := b.strict_gap (show A ⊂ B from ⟨s,fun rev => ne (Subset.antisymm s rev)⟩)
    (by have := a.count;omega)
  have := a.gap
  omega

theorem Copy.overlap (a : Copy A) (b : Copy B) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (sb : B ⊆ insert T G) (ne : A ≠ B) :
    A ∩ B = {T} ∧ verts A ∩ verts B = T ∧ A.card = 5 ∧ B.card = 5 ∧
      ∀ v ∈ T, deg A v = 2 ∧ deg B v = 2 ∧ deg (insert T G) v = 3 := by
  have ta := a.anchor_mem d sa
  have tb := b.anchor_mem d sb
  have ti := mem_inter.mpr ⟨ta,tb⟩
  have t3 := d.linear.card3 _ (sa ta)
  have n : (A ∪ B).card + 2 ≤ (verts (A ∪ B)).card := by
    have := d.gap (union_subset sa sb) ⟨T,mem_union_left _ ta⟩
    have ng : (verts (A ∪ B)).card ≠ (A ∪ B).card + 1 := a.no_join b d first rob sa sb ne
    omega
  rw [verts_union] at n
  have le : (verts A ∩ verts B).card ≤ (A ∩ B).card + 2 := by
    have := a.gap
    have := b.gap
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter (verts A) (verts B)
    omega
  have eq : A ∩ B = {T} := by
    symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr ti) ?_
    rw [card_singleton]
    by_contra! many
    have s : A ∩ B ⊂ A :=
      ⟨inter_subset_left,fun rev => a.no_subset b ne (rev.trans inter_subset_right)⟩
    have := (a.strict_gap s many).trans (card_le_card (subset_inter
      (verts_mono (inter_subset_left (s₁:=A) (s₂:=B))) (verts_mono inter_subset_right)))
    omega
  have pts : verts A ∩ verts B = T := by
    symm
    refine eq_of_subset_of_card_le (fun _ h => mem_inter.mpr
      ⟨mem_verts_of_mem ta h,mem_verts_of_mem tb h⟩) ?_
    rw [eq,card_singleton] at le
    omega
  have each : ∀ v ∈ T, deg A v = 2 ∧ deg B v = 2 ∧ deg (insert T G) v = 3 := by
    intro v hv
    have count : deg (A ∪ B) v + deg (A ∩ B) v = deg A v + deg B v := by
      unfold deg
      rw [filter_union,filter_inter_distrib]
      exact card_union_add_card_inter _ _
    rw [eq,show deg {T} v = 1 by
      unfold deg
      rw [filter_true_of_mem (by simpa using hv),card_singleton]] at count
    have := E757.deg_mono (union_subset sa sb) v
    have := d.subcubic_on first rob v hv
    have := a.low v (mem_verts_of_mem ta hv)
    have := b.low v (mem_verts_of_mem tb hv)
    omega
  refine ⟨eq,pts,a.count.resolve_right ?_,b.count.resolve_right ?_,each⟩
  · intro six
    obtain ⟨v,hv,hi⟩ := a.hub six ta
    have := each _ hv
    omega
  intro six
  obtain ⟨v,hv,hi⟩ := b.hub six tb
  have := each _ hv
  omega

end JSP621.Score
