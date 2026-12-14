module
public import JSP621.NoDouble
public import JSP621.MarkSum
public import JSP621.MarkExists

/-!
Replacing both defective blocks in one operation. The only bound used
on pieces containing new edges is e ≤ 4. The two new triples are
disjoint. All other pieces inherit the old numerical hypothesis.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K C O : System α}

def charge (O : System α) (e : Finset α) : ℕ := if e ∈ O then 2 else 3

def Mild (O C : System α) : Prop :=
  ∃ Q, Maximizing O C Q ∧ excess (value (charge O) C) (amount C Q) ≤ 4

/-- O is an ambient ordinary family. Only the edges of O that are
actually in C participate in scores or in the potential. -/
structure Marked (O C : System α) : Prop where
  ordinary : ClassQ O
  triples : ∀ e ∈ C, e.card = 3
  cr : Critical C
  co : Connected C
  used : (C \ O).Nonempty
  count : (C \ O).card ≤ 2
  separate : ∀ e ∈ C \ O, ∀ f ∈ C \ O, e ≠ f → Disjoint e f

def MarkBound (α : Type*) [DecidableEq α] (n : ℕ) : Prop :=
  ∀ O C : System α, Marked O C → size C + 26 < n → Mild O C

theorem mark_pair_step (h : FirstQ H) (mb : MarkBound α (size H))
    (cl : ClassQ O) (le : size O ≤ size H) (sc : C ⊂ O) (cr : Critical C)
    (co : Connected C) {P : Finset (Occ α)} (hp : Maximizing O C P)
    (pos : 0 ≤ excess (value unitCost C) (amount C P)) :
    DefectivePairs C P Prod.fst Prod.snd := by
  have s := (size_strict sc).trans_le le
  have ac := cl.sub sc.1
  have hn := ac.1.edges_nonempty
  have h3 : ∀ e ∈ C, e.card ≤ 3 := fun e he => (ac.1.1.card3 e he).le
  have ih : ∀ D ⊂ C, Critical D → Connected D → Core unitCost O D := by
    intro D hd r c
    exact (ClassRestriction (hd.1.trans sc.1)).mpr
      ((ClassRestriction hd.1).mp (h.smaller C ac s D hd.1 r c))
  have hpos := (nonnegative_iff hp).mpr pos
  by_contra no
  obtain ⟨a,_,b,_,f,j,u,v,x,y,p,q,hb,r⟩ := defective_replacement unitCost
    (fun _ _ => le_rfl) co hn cr h3 ih hpos hp.1 no
  let G := exterior C a b
  let A := armEdge f u p
  let B := armEdge j v q
  let M := replaceTwo C a b A B
  have go : G ⊆ O := (del_subset C _).trans sc.1
  have eq : O ∩ G = G := inter_eq_right.mpr go
  have ag := cl.sub go
  have a3 : A.card = 3 := r.cardA.trans (ac.1.1.card3 f (mem_sdiff.mp r.outsideA).1)
  have b3 : B.card = 3 := r.cardB.trans (ac.1.1.card3 j (mem_sdiff.mp r.outsideB).1)
  have tri : ∀ e ∈ M, e.card = 3 := by
    intro e he
    rcases mem_insert.mp he with h|he
    · exact h.symm ▸ a3
    rcases mem_insert.mp he with h|he
    · exact h.symm ▸ b3
    exact ag.1.1.card3 e he
  have hm : ∀ e ∈ M, e.Nonempty := fun e he => card_pos.mp (by rw [tri e he]; decide)
  have msize : size M + 26 ≤ size C := by
    have h1 : (verts M).card = (verts G).card := congrArg Finset.card r.support
    have h2 : M.card + 12 = C.card := r.card
    have h3 : (verts G).card + 14 ≤ (verts C).card := r.vertices
    unfold size
    omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical hm
  have kn : ∀ e ∈ K, e.Nonempty := fun e he => hm e (hk he)
  have wge : ∀ e ∈ M, 2 ≤ charge G e := by intro e _; unfold charge; split <;> decide
  have wle : ∀ e, charge G e ≤ unitCost e + 1 := by
    intro e; unfold charge unitCost; split <;> decide
  apply mark_impossible hb r unitCost (charge G) (fun _ _ => le_rfl) co hn cr h3 hpos ih
    (fun e he => by change e ∈ G at he; simp [charge,he,unitCost])
    (wle _) (wle _) wge K hk tk ck
  intro D hd spec
  have dm := (isClosedIn_of_mem_comps hd).1.trans hk
  have sub : D \ G ⊆ ({A,B} : System α) := by
    intro e he
    obtain ⟨he,ne⟩ := mem_sdiff.mp he
    rcases mem_insert.mp (dm he) with he|he
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_singleton.mpr ((mem_insert.mp he).resolve_right ne))
  have ds : size D + 26 < size H := by have := size_sub dm; omega
  have used : (D \ G).Nonempty := by
    rcases spec with ha|hb
    · exact ⟨_,mem_sdiff.mpr ⟨ha,r.newA⟩⟩
    exact ⟨_,mem_sdiff.mpr ⟨hb,r.newB⟩⟩
  have sp : Disjoint A B := r.disjoint
  have valid : Marked G D := by
    refine ⟨ag,fun _ he => tri _ (dm he),ck.component kn hd,component_connected kn hd,
      used,(card_le_card sub).trans ((card_insert_le _ _).trans (by rw [card_singleton])),?_⟩
    intro e he f hf ne
    have ee := sub he
    have ef := sub hf
    simp only [mem_insert,mem_singleton] at ee ef
    rcases ee with rfl|rfl <;> rcases ef with rfl|rfl
    · exact (ne rfl).elim
    · exact sp
    · exact sp.symm
    exact (ne rfl).elim
  have ans := mb G D valid ds
  unfold Mild at ans
  change ∃ Q, Maximizing (O ∩ G) D Q ∧ excess (value (charge G) D) (amount D Q) ≤ 4
  rw [eq]
  exact ans

theorem FirstQ.prior_pairs (h : FirstQ H) (mb : MarkBound α (size H)) : PriorPairs H := by
  intro O cl le C sc cr co
  obtain ⟨P,hp⟩ := exists_maximizing O C
  exact ⟨P,hp,fun e => mark_pair_step h mb cl le sc cr co hp (by omega)⟩

end JSP621.Score
