module
public import JSP621.GridFees

/-! Component costs for the two grid constraints. A component
containing the triple alone has two compulsory non-leaf positions.
This saves four units in the empty-packing branch. -/
@[expose] public section
namespace JSP621.Score.GridData
open E757 PA757 Finset Packing Five
variable {α : Type*} [DecidableEq α] {H N B C K : System α}
  {F P T V : Finset α}
local notation "M" => insert P (insert T B)
local notation "bC" => bill B K F P T (verts C)

def missing (K : System α) (P T : Finset α) :=
  (if P ∈ K then ∅ else P) ∪ (if T ∈ K then ∅ else T)

noncomputable def sides (B K : System α) (F : Finset α) :=
  (comps K).filter fun C => C ⊆ B ∧ Disjoint (verts C) F

variable (d : GridData H N B F P T V)
include d

theorem piece_mark (hk : K ⊆ M) (ck : Critical K) (hc : C ∈ comps K)
    (mark : ¬ C ⊆ B) :
    6 * value unitCost C + (if P ∈ C ∧ T ∈ C then (8 : ℤ) else 0) ≤
      2 * (bC : ℤ) + (if P ∈ C then (18 : ℤ) else 0) + (if T ∈ C then (14 : ℤ) else 0) := by
  have kn := fun e (h : e ∈ K) => d.nonempty e (hk h)
  have cr := ck.component kn hc
  have co := component_connected kn hc
  have cs := (isClosedIn_of_mem_comps hc).1.trans hk
  let O := C ∩ B
  have os : O ⊆ C := inter_subset_left
  have ob : O ⊆ B := inter_subset_right
  have cl := d.cl.sub ob
  have small := (Nat.add_le_add_right (size_sub cs) 7).trans_lt d.small
  have fresh := d.fresh.mono_right (verts_mono cs)
  have room := d.room
  have ms : C \ O ⊆ {P,T} := by
    intro e he
    obtain ⟨ec,eo⟩ := mem_sdiff.mp he
    exact mem_insert.mpr ((mem_insert.mp (cs ec)).imp_right fun h =>
      mem_singleton.mpr ((mem_insert.mp h).resolve_right fun eb => eo (mem_inter.mpr ⟨ec,eb⟩)))
  have nt : T ∉ O := fun h => d.triple_out (ob h)
  have fam : ∀ Q, Family O C Q → Family B C Q :=
    fun _ h => ⟨fun _ ha => ⟨(h.1 _ ha).1.trans ob,(h.1 _ ha).2⟩,h.2⟩
  have ct : (C \ O).card ≤ 2 := (card_le_card ms).trans card_le_two
  have one : P ∉ C ∨ T ∉ C → (C \ O).card ≤ 1 := by
    rintro (n|n)
    · exact (card_le_card (show C \ O ⊆ {T} from fun _ h =>
        (mem_insert.mp (ms h)).resolve_left fun eq => n (eq ▸ (mem_sdiff.mp h).1))).trans
        (card_singleton _).le
    exact (card_le_card (show C \ O ⊆ {P} from fun _ h => mem_singleton.mpr
      ((mem_insert.mp (ms h)).resolve_right fun eq => n (mem_singleton.mp eq ▸ (mem_sdiff.mp h).1)))).trans
      (card_singleton _).le
  obtain ⟨Y,yt,ny,priv⟩ := d.reserve ob nt
  by_cases pc : P ∈ C
  · have pm : P ∈ C \ O := mem_sdiff.mpr ⟨pc,fun h => d.pair_out (ob h)⟩
    have other : ∀ e ∈ C \ O, e ≠ P → e.card = 3 ∧
        ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ O, ¬ J ⊆ g := by
      intro e he ne
      rw [mem_singleton.mp ((mem_insert.mp (ms he)).resolve_left ne)]
      exact ⟨d.three,Y,yt,ny,priv⟩
    obtain ⟨Q,hq,low⟩ := d.first.marked_pair os cl cr co pm d.two ct other
      (by omega) ⟨V,by omega,fresh⟩
    have := d.transfer hk hc (fam _ hq)
    unfold gap excess at low
    by_cases tc : T ∈ C
    · simp only [pc,tc,and_self,ite_true];omega
    have := one (Or.inr tc)
    simp only [pc,tc,and_false,ite_true,ite_false];omega
  have unique : ∀ e ∈ C \ O, e = T := fun _ he =>
    mem_singleton.mp ((mem_insert.mp (ms he)).resolve_left fun eq => pc (eq ▸ (mem_sdiff.mp he).1))
  have tc : T ∈ C := by
    obtain ⟨e,ec,eb⟩ := not_subset.mp mark
    exact unique _ (mem_sdiff.mpr ⟨ec,fun h => eb (ob h)⟩) ▸ ec
  have m : Markable C O := by
    refine ⟨os,cl,cr,co,?_,by omega,fun _ => Y,?_,?_⟩
    · intro e ec
      by_cases eo : e ∈ O
      · exact cl.1.1.card3 e eo
      rw [unique _ (mem_sdiff.mpr ⟨ec,eo⟩)];exact d.three
    · exact fun _ he _ hf _ => (unique _ he).trans (unique _ hf).symm
    intro e he
    rw [unique _ he]
    exact ⟨yt,ny,priv⟩
  have count := one (Or.inl pc)
  obtain ⟨Q,hq,alt⟩ := d.first.marked m (by omega) ⟨V,by omega,fresh⟩
  have := d.transfer hk hc (fam _ hq)
  have := d.triple_floor (K:=K) tc
  simp only [pc,tc,false_and,ite_true,ite_false]
  unfold gap excess at alt
  rcases alt with h|⟨h,_⟩|⟨h,rfl⟩
  · omega
  · omega
  simp only [amount,total,sum_empty] at h
  omega

theorem piece_old (hk : K ⊆ M) (ck : Critical K) (hc : C ∈ comps K)
    (cb : C ⊆ B) (touch : ¬ Disjoint (verts C) F) :
    6 * value unitCost C ≤ 2 * (bC : ℤ) +
      6 * ((verts C ∩ (missing K P T ∩ F)).card : ℤ) := by
  obtain ⟨x,xc,xf⟩ := not_disjoint_iff.mp touch
  have cs := isClosedIn_of_mem_comps hc
  have kn := fun e (h : e ∈ K) => d.nonempty e (hk h)
  have bad : ¬ Compatible C := by
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp xc
    exact leaf_not_compatible he xe (d.cl.1.1.card3 _ (cb he)) fun _ h y =>
      card_le_one.mp (d.low x xf) _ (mem_filter.mpr ⟨cb h,y⟩)
        _ (mem_filter.mpr ⟨cb he,xe⟩)
  have miss : x ∈ missing K P T := by
    unfold missing
    rcases mem_union.mp (d.cover xf) with xp|xt
    · have n : P ∉ K := fun h => d.pair_out (cb (cs.2 _ h (not_disjoint_iff.mpr ⟨x,xp,xc⟩)))
      simp [n,xp]
    have n : T ∉ K := fun h => d.triple_out (cb (cs.2 _ h (not_disjoint_iff.mpr ⟨x,xt,xc⟩)))
    simp [n,xt]
  have pos := card_pos.mpr (show (verts C ∩ (missing K P T ∩ F)).Nonempty from
    ⟨x,mem_inter.mpr ⟨xc,mem_inter.mpr ⟨miss,xf⟩⟩⟩)
  obtain ⟨Q,hq⟩ := exists_maximizing B C
  have sz : size B < size H := (size_strict d.bs).trans_le d.sn
  have bnd := (d.first.smaller B d.cl sz C cb (ck.component kn hc) (component_connected kn hc) Q hq).1
    |>.resolve_right (fun h => bad h.2.2)
  have := d.transfer hk hc hq.1
  unfold excess at bnd
  omega

theorem piece (hk : K ⊆ M) (ck : Critical K) (hc : C ∈ comps K) :
    ∃ k : ℕ, (C ∈ sides B K F → Slots N C k) ∧
    6 * value unitCost C + (if P ∈ C ∧ T ∈ C then (8 : ℤ) else 0) ≤
      2 * (bC : ℤ) + (if P ∈ C then (18 : ℤ) else 0) + (if T ∈ C then (14 : ℤ) else 0) +
      6 * ((verts C ∩ (missing K P T ∩ F)).card : ℤ) +
      (if C ∈ sides B K F then (3 : ℤ) * k else 0) := by
  by_cases cb : C ⊆ B
  · have np : P ∉ C := fun h => d.pair_out (cb h)
    have nt : T ∉ C := fun h => d.triple_out (cb h)
    by_cases touch : Disjoint (verts C) F
    · have kn := fun e (h : e ∈ K) => d.nonempty e (hk h)
      have s : C ⊂ N := lt_of_le_of_lt cb d.bs
      obtain ⟨k,_,slots,le⟩ := exterior_charge d.first d.lin d.cr d.co d.rob d.sn
        (d.cl.sub cb) s (ck.component kn hc) (component_connected kn hc)
      have pos : (incidences N C).card ≤ bC := by
        rw [incidences,incidence_degree,bill]
        apply sum_le_sum
        intro x hx
        have := d.charge_point hk hc hx (disjoint_left.mp touch hx)
        have := split_degree s.1 x
        omega
      have yes : C ∈ sides B K F := mem_filter.mpr ⟨hc,cb,touch⟩
      refine ⟨k,fun _ => slots,?_⟩
      simp only [np,nt,false_and,ite_false,yes,ite_true]
      omega
    have := d.piece_old hk ck hc cb touch
    refine ⟨0,fun h => (touch (mem_filter.mp h).2.2).elim,?_⟩
    simp [np,nt]
    omega
  have := d.piece_mark hk ck hc cb
  refine ⟨0,fun h => (cb (mem_filter.mp h).2.1).elim,?_⟩
  simp only [Nat.cast_zero,mul_zero,ite_self,add_zero]
  omega
end JSP621.Score.GridData
