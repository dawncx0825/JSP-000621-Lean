module
public import JSP621.P3
public import JSP621.RawPairs
public import JSP621.SharpDegree

/-!
Value-three reduction, sections 1–2 of the supplied P3 proof.
The local numerical hypothesis is FirstQ.ih. Its exceptional alternative
is incompatible with a leaf, and its equality clause holds for every
maximizing family. No new ambient system is used in this reduction.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α}
  {Q : Finset (Occ α)} {x : α} {c : System α → ℕ}

/-- A position in the original system whose point is a leaf in the component. -/
def LeafHit (H C : System α) : Prop :=
  ∃ p ∈ incidences H C, deg C p.2 = 1

theorem LeafHit.free (h : LeafHit H C) : Free H C := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,hp,fun a ha hi => by have := ha.degree hi;omega⟩

theorem LeafHit.incompatible (h : LeafHit H C) (ha : InA C) : ¬ Compatible C := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨e,he,pe⟩ := in_verts_iff.mp (point_mem hp)
  exact leaf_not_compatible he pe (ha.1.card3 _ he) (fun d hd' pd =>
    card_le_one.mp (show (C.filter (p.2 ∈ ·)).card ≤ 1 from hd.le)
      _ (mem_filter.mpr ⟨hd',pd⟩) _ (mem_filter.mpr ⟨he,pe⟩))

/-- A free position cannot occur in the contact budget of any member. -/
theorem Free.contact_lt (free : Free H C) (rob : Robust H) (s : C ⊆ H)
    (hq : Maximizing H C Q) : amount C Q + Q.card < (incidences H C).card := by
  obtain ⟨p,hp,off⟩ := free
  have sm : ∑ a ∈ Q, (score C a.1 a.2 + 1) ≤
      ∑ a ∈ Q, (positions (H \ C) a.2).card := by
    apply sum_le_sum
    intro a ha
    have hv := hq.1.1 a ha
    have hm := rob a (hv.mono s)
    rw [positions_add s hv.2.1] at hm
    have := hq.2.1 a ha
    unfold score at this ⊢
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ← card_biUnion (disjoint_positions (H \ C) hq.1.2)] at sm
  apply lt_of_le_of_lt sm
  apply card_lt_card
  constructor
  · intro q h
    obtain ⟨a,ha,hq'⟩ := mem_biUnion.mp h
    exact positions_subset _ (hq.1.1 a ha).support hq'
  intro rev
  obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (rev hp)
  exact off a (hq.1.1 a ha) (mem_inter.mp (mem_sigma.mp pa).2).2

theorem LeafHit.strict (leaf : LeafHit H C) (h : FirstQ H) (rob : Robust H)
    (s : C ⊂ H) (r : Critical C) (co : Connected C)
    {k : ℕ} (sh : Sharp H C k) :
    6 * value unitCost C < 2 * ((incidences H C).card : ℤ) + 3 * k := by
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  have num := (h.ih C s r co Q hq).1.resolve_right
    (fun a => leaf.incompatible (h.cl.1.mono s.1) a.2.2)
  have pos := leaf.free.contact_lt rob s.1 hq
  have cnt : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  unfold excess at num
  apply lt_of_le_of_ne sh.2.2.1
  intro tie
  have := (sh.2.2.2 tie).1
  omega

def NearLow (H : System α) (x : α) : Prop :=
  ∃ e ∈ H, x ∈ e ∧ ∃ y ∈ e, x ≠ y ∧ deg H y ≤ 2

theorem NearLow.leaf (low : NearLow H x) (hk : K ⊆ del H {x})
    (lost : verts H \ verts K = {x}) :
    ∃ C ∈ comps K, LeafHit H C := by
  obtain ⟨e,he,xe,y,ye,ne,dy⟩ := low
  have yk : y ∈ verts K := by
    by_contra no
    have := mem_sdiff.mpr ⟨mem_verts_of_mem he ye,no⟩
    exact ne (mem_singleton.mp (lost ▸ this : y ∈ ({x} : Finset α))).symm
  have yc := mem_verts_compOf yk
  have hc : compOf K y ∈ comps K := mem_comps.mpr ⟨y,yk,rfl⟩
  have nc : e ∉ compOf K y := fun ec =>
    disjoint_left.mp (mem_filter.mp (hk ((isClosedIn_of_mem_comps hc).1 ec))).2 xe
      (mem_singleton_self _)
  have sub : compOf K y ⊆ H.erase e := by
    intro g hg
    exact mem_erase.mpr ⟨fun eq => nc (eq ▸ hg),
      (mem_filter.mp (hk ((isClosedIn_of_mem_comps hc).1 hg))).1⟩
  refine ⟨_,hc,⟨e,y⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,nc⟩,mem_inter.mpr ⟨ye,yc⟩⟩,?_⟩
  change deg (compOf K y) y = 1
  have := E757.deg_mono sub y
  have := E757.deg_erase_add_one he ye
  have := one_le_deg yc
  omega

/-- Every critical reduction after deleting the given point obeys these
bounds. The last two rows distinguish whether a further edge was removed. -/
structure P3Cut (H : System α) (x : α) (K : System α) (c : System α → ℕ) : Prop where
  sub : K ⊆ del H {x}
  critical : Critical K
  drop : tau H = tau K + 1
  lost : verts H \ verts K = {x}
  sharp : ∀ C ∈ comps K, Sharp H C (c C)
  leaf : deg H x = 3 → ∃ C ∈ comps K, LeafHit H C
  pos : (incidences H K).card = 2 * deg H x + 3 * (del H {x} \ K).card
  cases :
    (deg H x = 4 ∧ K = del H {x} ∧ (∑ C ∈ comps K, c C) = 3 ∧ value unitCost K = 4) ∨
    (deg H x = 3 ∧ (del H {x} \ K).card = 1 ∧ (∑ C ∈ comps K, c C) = 3 ∧
      value unitCost K = 4) ∨
    (deg H x = 3 ∧ K = del H {x} ∧ 1 ≤ ∑ C ∈ comps K, c C ∧
      (∑ C ∈ comps K, c C) ≤ 2 ∧ value unitCost K = 2)

theorem FirstQ.p3_delete (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (hd : deg H x = 4 ∨ deg H x = 3 ∧ NearLow H x)
    (hk : K ⊆ del H {x}) (tk : tau K = tau (del H {x})) (ck : Critical K) :
    ∃ c, P3Cut H x K c := by
  have rob := h.three_contacts z
  have a := h.cl.1
  have s : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  have kn := (a.mono s.1).edges_nonempty
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have st := h.step hp
  have dx : deg H x = 4 ∨ deg H x = 3 := hd.imp_right And.left
  have drop : tau H = tau K + 1 := by
    have := h.cr.strict_drop a.edges_nonempty s
    have := tau_le_tau_del_add_one a.edges_nonempty x
    omega
  have edges := card_eq_card_del_add_deg H x
  have extra := card_sdiff_add_card_eq_card hk
  have cut := card_sdiff_add_card_eq_card s.1
  have lost : verts H \ verts K = {x} := by
    have incl := (removed_subset (singleton_subset_iff.mpr hx)).trans
      (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
    apply Eq.symm
    apply eq_of_subset_of_card_le incl
    rw [card_singleton]
    have := (st.sharp_vertex rob hx hk tk ck).1
    omega
  have pos : (incidences H K).card = 2 * deg H x + 3 * (del H {x} \ K).card := by
    have := lost_budget a s.1
    rw [lost,sum_singleton] at this
    omega
  have bal : value unitCost K = 2 * (deg H x : ℤ) - 4 + 2 * (del H {x} \ K).card := by
    have := card_sdiff_add_card_eq_card (verts_mono s.1)
    rw [lost,card_singleton] at this
    rw [ordinary_value] at eq ⊢
    omega
  obtain ⟨c,sh,cap,sum,_⟩ := st.sharp_sum rob s ck
  have leaf : deg H x = 3 → ∃ C ∈ comps K, LeafHit H C :=
    fun d => ((hd.resolve_left (by omega)).2).leaf hk lost
  refine ⟨c,hk,ck,drop,lost,sh,leaf,pos,?_⟩
  let bonus : ℤ := if deg H x = 3 then 1 else 0
  have cases : ((deg H x : ℤ) = 4 ∧ bonus = 0) ∨ ((deg H x : ℤ) = 3 ∧ bonus = 1) := by
    unfold bonus
    split <;> omega
  have charge : 6 * value unitCost K + bonus ≤
      2 * (2 * (deg H x : ℤ) + 3 * (del H {x} \ K).card) + 3 * (∑ C ∈ comps K, c C : ℕ) := by
    unfold bonus
    split
    · rename_i d
      obtain ⟨C,hc,hl⟩ := leaf d
      have lt := hl.strict h rob (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 s)
        (ck.component kn hc) (component_connected kn hc) (sh C hc)
      have stsum := sum_lt_sum (s := comps K) (fun D hm => (sh D hm).2.2.1) ⟨C,hc,lt⟩
      simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at stsum
      have := positions_bound H K
      omega
    omega
  have none : (del H {x} \ K).card = 0 → K = del H {x} :=
    fun _ => eq_of_subset_of_card_le hk (by omega)
  have ans := P3.deletion cases (by omega) bal (by omega) charge
  rcases ans with hd'|hd'|hd'
  · exact Or.inl ⟨by omega,none (by omega),by omega,hd'.2.2.2⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hd'.2.2.2⟩)
  exact Or.inr (Or.inr ⟨by omega,none (by omega),by omega,by omega,hd'.2.2.2.2⟩)

end JSP621.Score
