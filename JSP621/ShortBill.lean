module
public import JSP621.TerminalShortBase
public import JSP621.RestoreTab

/-! In a shortening, the deleted old edges and two designated
positions suffice to charge every side and every old block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K S J : System α}
  {x y t u v w r s : α} {f l : Finset α} {V W : Finset α} {b : Occ α}

def hitCost (x : α) (V : Finset α) : ℕ := if x ∈ V then 1 else 0
def bill (J : System α) (w r : α) (V : Finset α) : ℕ :=
  (positions J V).card + hitCost w V + hitCost r V

theorem hit_le (x : α) (V : Finset α) : hitCost x V ≤ 1 := by
  unfold hitCost;split <;> omega

theorem hit_union (d : Disjoint V W) (p : α) :
    hitCost p (V ∪ W) = hitCost p V + hitCost p W := by
    have no : p ∈ V → p ∉ W := fun hp => disjoint_left.mp d hp
    simp only [hitCost,mem_union]
    split_ifs <;> first | rfl | tauto

theorem bill_union (J : System α) (w r : α) (d : Disjoint V W) :
    bill J w r (V ∪ W) = bill J w r V + bill J w r W := by
  have eq : positions J (V ∪ W) = positions J V ∪ positions J W := by
    ext p
    simp only [positions,mem_sigma,mem_inter,mem_union];tauto
  have dj : Disjoint (positions J V) (positions J W) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp d (mem_inter.mp (mem_sigma.mp hi).2).2
      (mem_inter.mp (mem_sigma.mp hj).2).2
  unfold bill
  rw [eq,card_union_of_disjoint dj,hit_union d,hit_union d]
  omega

theorem bill_bound (h3 : ∀ e ∈ J, e.card ≤ 3) (w r : α) (V : Finset α) :
    bill J w r V ≤ 3 * J.card + 2 ∧
    (3 * J.card + 2 ≤ bill J w r V → w ∈ V ∧ r ∈ V ∧ verts J ⊆ V) := by
  have le : ∀ e ∈ J, (e ∩ V).card ≤ 3 := fun e he =>
    (card_le_card inter_subset_left).trans (h3 _ he)
  have bd := sum_le_sum le
  rw [sum_const,smul_eq_mul,mul_comm] at bd
  unfold bill positions
  rw [card_sigma]
  have := hit_le w V
  have := hit_le r V
  refine ⟨by omega,fun eq => ⟨?_,?_,?_⟩⟩
  · by_contra no
    simp [hitCost,no] at eq
    split at eq <;> omega
  · by_contra no
    simp [hitCost,no] at eq
    split at eq <;> omega
  intro z hz
  obtain ⟨e,he,ze⟩ := in_verts_iff.mp hz
  by_contra no
  have ss : e ∩ V ⊂ e := ⟨inter_subset_left,fun rev => no (mem_inter.mp (rev ze)).2⟩
  have lt := sum_lt_sum le ⟨e,he,(card_lt_card ss).trans_le (h3 _ he)⟩
  rw [sum_const,smul_eq_mul,mul_comm] at lt
  omega

theorem pos_add_one (e : Finset α) (J : System α) (V : Finset α) :
    (positions (insert e J) V).card ≤ (e ∩ V).card + (positions J V).card := by
  unfold positions
  rw [card_sigma,card_sigma]
  by_cases he : e ∈ J
  · rw [insert_eq_of_mem he];omega
  rw [sum_insert he]

theorem tri_load (a b c : α) (V : Finset α) :
    (({a,b,c} : Finset α) ∩ V).card ≤ hitCost a V + hitCost b V + hitCost c V := by
  have put : ∀ z (U : Finset α), (insert z U ∩ V).card ≤ hitCost z V + (U ∩ V).card := by
    intro z U
    by_cases h : z ∈ V
    · rw [insert_inter_of_mem h,hitCost,if_pos h,add_comm];exact card_insert_le _ _
    rw [insert_inter_of_notMem h,hitCost,if_neg h,zero_add]
  have one : (({c} : Finset α) ∩ V).card ≤ hitCost c V + ((∅ : Finset α) ∩ V).card := put c ∅
  simp only [empty_inter,card_empty] at one
  have := put a {b,c}
  have := put b {c}
  omega

theorem Short.side_bill (a : Short H G f l x y t u v w r s) (K : System α)
    (vs : V ⊆ verts G \ {u,v}) :
    (positions (insert f G \ K) V).card ≤ bill (G.erase {u,v,w} \ K) w r V := by
  let J := G.erase {u,v,w} \ K
  have sub : insert f G \ K ⊆ insert f (insert {u,v,w} J) := by
    intro e he
    simp only [J,mem_insert,mem_sdiff,mem_erase] at *
    tauto
  have bd := card_le_card (show positions (insert f G \ K) V ⊆
      positions (insert f (insert {u,v,w} J)) V from fun _ h =>
    mem_sigma.mpr ⟨sub (mem_sigma.mp h).1,(mem_sigma.mp h).2⟩)
  have ub := pos_add_one f (insert {u,v,w} J) V
  have l := pos_add_one {u,v,w} J V
  have nx : x ∉ V := fun h => disjoint_left.mp a.term.data.fresh (mem_sdiff.mp (vs h)).1 (by simp)
  have nu : u ∉ V := fun h => (mem_sdiff.mp (vs h)).2 (by simp)
  have nv : v ∉ V := fun h => (mem_sdiff.mp (vs h)).2 (by simp)
  have e := tri_load u v w V
  have b := tri_load x u r V
  simp only [hitCost,if_neg nx,if_neg nu,if_neg nv] at e b
  rw [← a.left] at b
  change _ ≤ bill J w r V
  unfold bill hitCost
  omega

end JSP621.Score
