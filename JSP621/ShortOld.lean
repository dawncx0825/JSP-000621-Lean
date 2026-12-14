module
public import JSP621.ShortBill

/-! Local transfer for blocks not using the replacement triple. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K S J : System α}
  {x y t u v w r s : α} {f l : Finset α} {V : Finset α} {b : Occ α}

theorem pos_cut {C D : System α} (h : C ⊆ D) (X : Finset α) :
    (positions (D \ C) X).card + (positions C X).card = (positions D X).card := by
  unfold positions
  rw [card_sigma,card_sigma,card_sigma,sum_sdiff h]

theorem Short.old_cost (a : Short H G f l x y t u v w r s)
    (rob : Robust H) (hk : K ⊆ shortModel G t u v w)
    (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S)
    (hb : Valid S S b) (no : ({t,u,v} : Finset α) ∉ b.1) :
    score S b.1 b.2 ≤ bill (G.erase {u,v,w} \ K) w r b.2 + hitCost s b.2 ∧
    (u ∉ b.2 → v ∉ b.2 →
      score S b.1 b.2 ≤ bill (G.erase {u,v,w} \ K) w r b.2) := by
  let T : Finset α := {t,u,v}
  let e : Finset α := {u,v,w}
  let J := G.erase e \ K
  have sk := (isClosedIn_of_mem_comps hs).1
  have bg : b.1 ⊆ G := fun _ h => mem_of_mem_erase
    ((mem_insert.mp (hk (sk (hb.2.1 h)))).resolve_left (fun eq => no (eq ▸ h)))
  have bh := bg.trans a.term.sub.2.2
  have vg := (show Valid G G b from ⟨bg,bg,hb.2.2⟩).support
  have nt : t ∉ verts G := fun h => disjoint_left.mp a.term.data.fresh h (by simp)
  have tn : T ∉ G.erase e := fun h => nt (mem_verts_of_mem (mem_of_mem_erase h) (by simp [T]))
  have pos : (positions H b.2).card ≤ (positions G b.2).card +
      hitCost u b.2 + hitCost v b.2 + hitCost r b.2 + hitCost s b.2 := by
    have nx : x ∉ b.2 := fun h => disjoint_left.mp a.term.data.fresh (vg h) (by simp)
    have ny : y ∉ b.2 := fun h => disjoint_left.mp a.term.data.fresh (vg h) (by simp)
    have d := pos_add_one {t,x,y} (insert f (insert l G)) b.2
    have sh := a.term.shape
    unfold Leaf.swap at sh
    rw [← sh,disjoint_iff_inter_eq_empty.mp (a.term.data.fresh.symm.mono_right vg),card_empty] at d
    have := pos_add_one f (insert l G) b.2
    have := pos_add_one l G b.2
    have p := tri_load x u r b.2
    have q := tri_load y v s b.2
    rw [← a.left,show hitCost x b.2 = 0 by simp [hitCost,nx]] at p
    rw [← a.right,show hitCost y b.2 = 0 by simp [hitCost,ny]] at q
    omega
  have kc : (positions J b.2).card + (positions K b.2).card =
      (T ∩ b.2).card + (positions (G.erase e) b.2).card := by
    have eq : insert T (G.erase e) \ K = J := by
      have : T ∈ K := sk tk
      ext i;simp only [J,mem_sdiff,mem_insert];grind
    have got := pos_cut (show K ⊆ insert T (G.erase e) from hk) b.2
    rw [eq] at got
    unfold positions at *
    rw [card_sigma (s := insert T (G.erase e)),sum_insert tn] at got
    rw [card_sigma (s := G.erase e)]
    exact got
  have ps : positions K b.2 ⊆ positions S b.2 := by
    intro i hi
    obtain ⟨hd,hw⟩ := mem_sigma.mp hi
    exact mem_sigma.mpr ⟨(isClosedIn_of_mem_comps hs).2 _ hd
      (not_disjoint_iff.mpr ⟨_,(mem_inter.mp hw).1,hb.support (mem_inter.mp hw).2⟩),hw⟩
  have keep : T ∈ S \ b.1 := mem_sdiff.mpr ⟨tk,no⟩
  have low : (T ∩ b.2).card ≤ (positions (S \ b.1) b.2).card := by
    unfold positions;rw [card_sigma]
    exact single_le_sum (f := fun i => (i ∩ b.2).card) (fun _ _ => Nat.zero_le _) keep
  have th : hitCost u b.2 + hitCost v b.2 ≤ (T ∩ b.2).card := by
    have le := card_le_card (inter_subset_inter (show ({u,v} : Finset α) ⊆ T from
      subset_insert _ _) (Subset.refl b.2))
    have g : (({u,v} : Finset α) ∩ b.2).card = hitCost u b.2 + hitCost v b.2 := by
      by_cases hu : u ∈ b.2 <;> by_cases hv : v ∈ b.2 <;>
        simp [hitCost,hu,hv,insert_inter_of_mem,insert_inter_of_notMem,a.uv]
    omega
  have pg : (positions G b.2).card ≤ (e ∩ b.2).card + (positions (G.erase e) b.2).card := by
    have le := pos_add_one e (G.erase e) b.2
    rwa [insert_erase (show e ∈ G from a.edge)] at le
  have pe : (e ∩ b.2).card ≤ hitCost u b.2 + hitCost v b.2 + hitCost w b.2 :=
    tri_load _ _ _ _
  have := card_le_card ps
  have := rob b ⟨bh,bh,hb.2.2⟩
  have := pos_cut bh b.2
  have := pos_cut hb.2.1 b.2
  have := hit_le s b.2
  change score S b.1 b.2 ≤ bill J w r b.2 + hitCost s b.2 ∧
    (u ∉ b.2 → v ∉ b.2 → score S b.1 b.2 ≤ bill J w r b.2)
  unfold score bill
  refine ⟨by omega,fun nu nv => ?_⟩
  have : hitCost u b.2 = 0 := by simp [hitCost,nu]
  have : hitCost v b.2 = 0 := by simp [hitCost,nv]
  omega

end JSP621.Score
