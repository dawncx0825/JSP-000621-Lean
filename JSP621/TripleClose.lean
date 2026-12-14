module
public import JSP621.TripleReduce
public import JSP621.TripleReserve
public import JSP621.TripleSpecial
public import JSP621.TripleLimits
public import JSP621.TripleSum
public import JSP621.SimpleTwo

/-! Combine the three-arm prescription construction, the marked
components, and the matching bound on all remaining components. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H M L C : System α} {P A : Finset (Occ α)}
  {p : Occ α → α} {f j T : Finset α} {δ : ℕ}

/-- Only the nonsimple component can have a two-point edge. -/
def PairBill (M : System α) : Prop :=
  ∀ {K O : System α} {f : Finset α}, O ⊆ K → ClassQ O → Critical K → Connected K →
    f ∈ K \ O → f.card = 2 → (K \ O).card ≤ 2 →
    (∀ e ∈ K \ O, e ≠ f → e.card = 3 ∧ ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ O, ¬ J ⊆ g) →
    size K + 6 < size M → (∃ V : Finset α, 4 ≤ V.card ∧ Disjoint V (verts K)) →
    ∃ Q, Family O K Q ∧ gap K Q ≤ 2 * (K \ O).card + 4

namespace Reduced
local notation "G" => outer H A
variable {d : Agenda H P A p} (r : Reduced d L f δ)
include r

theorem two_toll (hc : C ∈ comps L) (one : C \ G = {T}) (len : T.card = 3) :
    2 ≤ toll H G L C := by
  have sub := (isClosedIn_of_mem_comps hc).1
  have tm : T ∈ C \ G := by rw [one];simp
  obtain ⟨e,he,eq⟩ := mem_image.mp (r.ls (sdiff_subset_sdiff sub (Subset.refl _) tm))
  have dec : insert T (C ∩ G) = C := by
    ext i
    have same := congrArg (fun B : System α => i ∈ B) one
    simp only [mem_insert,mem_inter,mem_sdiff,mem_singleton] at same ⊢
    tauto
  have cg : C ∩ G ⊆ G := inter_subset_right
  have nt : T ∉ C ∩ G := fun h => (mem_sdiff.mp tm).2 (mem_inter.mp h).2
  have cost := simple_two (d.valid _ he) d.s eq.symm len cg
    (by rw [dec];exact r.cr.component r.hn hc) nt
  rw [dec] at cost
  exact toll_simple d.s.strict.1 hc one len cost

theorem component (first : FirstQ M) (bill : PairBill M) (cl : ClassQ H) (sm : size H ≤ size M)
    (hc : C ∈ comps L) (neg : ¬ C ⊆ G) :
    ∃ Q, Family H C Q ∧
    2 * value unitCost C ≤ (amount H Q : ℤ) + toll H G L C + 2 * (C \ G).card +
      (if f ∈ C \ G then (6 - 2 * δ : ℕ) else if (C \ G).card = 1 then 2 else 4 : ℕ) := by
  let O := C ∩ G
  have os : O ⊆ C := inter_subset_left
  have og : O ⊆ G := inter_subset_right
  have oh := og.trans d.s.strict.1
  have cs := (isClosedIn_of_mem_comps hc).1
  have ms : C \ G ⊆ L \ G := sdiff_subset_sdiff cs (Subset.refl _)
  have eq : C \ O = C \ G := by ext; simp only [O,mem_sdiff,mem_inter];tauto
  have oc := cl.sub oh
  have cr := r.cr.component r.hn hc
  have co := component_connected r.hn hc
  have space : size C + 15 < size M :=
    (Nat.add_le_add_right (size_sub cs) _).trans_lt (r.room.trans_le sm)
  have small := (card_le_card ms).trans (r.le.trans r.max)
  have w := d.s.mid_card
  have sep := r.away.mono_right (verts_mono cs)
  have ag : ∀ Q, Family O C Q → Family G C Q := fun _ hq => family_up og hq
  have transfer : ∀ Q, Family O C Q → amount C Q ≤ amount H Q + toll H G L C :=
    fun _ hq => toll_transfer d.s.strict.1 hc (ag _ hq)
  by_cases bad : f ∈ C \ G
  · have hf := ms bad
    obtain ⟨hd,sz⟩ := r.pair hf
    have low := d.s.min_score
    have enough := r.extra hf
    have lim := (card_le_card ms).trans r.le
    have single : ∀ e ∈ C \ O, e ≠ f → e.card = 3 ∧
        ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ O, ¬ J ⊆ g := by
      rw [eq]
      intro e he ne
      have len := r.three _ (ms he) ne
      obtain ⟨J,_,hj⟩ := d.reserve {e} (singleton_subset_iff.mpr (r.ls (ms he)))
        (by simpa using len)
      obtain ⟨a,b,avoid⟩ := hj _ (mem_singleton_self e)
      exact ⟨len,J e,a,b,fun g hm => avoid _ (og hm)⟩
    obtain ⟨Q,hq,hg⟩ := bill os oc cr co (eq.symm ▸ bad) sz (by rw [eq];omega) single
      (by omega) ⟨mid A,by omega,sep⟩
    refine ⟨Q,family_up oh hq,?_⟩
    rw [ite_eq_left bad,hd]
    rw [eq] at hg
    have := transfer _ hq
    unfold gap excess at hg
    omega
  have three : ∀ e ∈ C \ G, e.card = 3 :=
    fun e he => r.three _ (ms he) (fun h => bad (h ▸ he))
  obtain ⟨J,inj,z⟩ := d.reserve (C \ G) (ms.trans r.ls) three
  have ready : Markable C O := by
    refine ⟨os,oc,cr,co,?_,by rw [eq];exact small,J,?_⟩
    · intro e he
      by_cases eg : e ∈ G
      · exact d.s.st.ha.1.card3 _ (d.s.strict.1 eg)
      exact three _ (mem_sdiff.mpr ⟨he,eg⟩)
    rw [eq]
    refine ⟨inj,fun e he => ?_⟩
    obtain ⟨a,b,n⟩ := z _ he
    exact ⟨a,b,fun _ h => n _ (og h)⟩
  obtain ⟨Q,hq,bound⟩ := first.marked ready (by rw [eq];omega)
    ⟨mid A,by rw [eq];omega,sep⟩
  refine ⟨Q,family_up oh hq,?_⟩
  rw [ite_eq_right bad]
  rw [eq] at bound
  have tr := transfer _ hq
  have ne := card_pos.mpr (sdiff_nonempty.mpr neg)
  by_cases one : (C \ G).card = 1
  · rw [ite_eq_left one]
    obtain ⟨T,ht⟩ := card_eq_one.mp one
    have bonus := r.two_toll hc ht (three _ (by rw [ht];simp))
    rcases bound with hb|⟨hb,_⟩|⟨hb,rfl⟩
    · unfold gap excess at hb;omega
    · unfold gap excess at hb;omega
    unfold gap excess amount total at hb
    rw [sum_empty] at hb
    omega
  rw [ite_eq_right one]
  unfold gap excess at bound
  omega

theorem impossible (first : FirstQ M) (bill : PairBill M) (cl : ClassQ H) (sm : size H ≤ size M) :
    False := by
  obtain ⟨cost,off⟩ := toll_limits d.s.strict.1 (verts H \ mid A) r.sv
    (fun _ _ => d.power r.ls _) d.s.pos_count r.cnt r.le d.s.st.ha.1.card3
  have data : TripleData H G L P (mid A) (amount H A) (tripleArms H A).card δ f :=
    ⟨d.s.st,d.s.eq,d.s.strict,r.cr,r.hn,r.gain,r.away,r.live,r.le,r.cap,r.max,d.s.min_score,
      r.short,r.extra,r.paid,r.val_gain,cost,off,fun _ h => d.s.restore h,
      fun _ h => r.component first bill cl sm h⟩
  exact data.impossible
end Reduced

theorem FirstQ.joint_of_pair (first : FirstQ M) (bill : PairBill M) : Joint M := by
  intro K cl sm Q st eq a ha b hb c hc ab ac bc x hx y hy z hz
  by_contra bad
  have s : FailedThree K Q a b c x y z := ⟨st,eq,ha,hb,hc,ab,ac,bc,hx,hy,hz,bad⟩
  obtain ⟨A,p,t⟩ := s.plan
  obtain ⟨d⟩ := t.agenda
  obtain ⟨L,f,δ,r⟩ := d.reduces
  exact r.impossible first bill cl sm.le
end JSP621.Score
