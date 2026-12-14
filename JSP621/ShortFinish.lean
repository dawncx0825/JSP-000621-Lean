module
public import JSP621.ShortPack

/-! Elimination of an old triple meeting two terminals, without
introducing a two-element edge or strengthening the induction. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K S : System α}
  {x y t u v w r s : α} {f l : Finset α} {P : Finset (Occ α)} {b : Occ α}

theorem Short.saturated (a : Short H G f l x y t u v w r s)
    (h : FirstQ H) (z : Blank H) (hk : K ⊆ shortModel G t u v w)
    (ck : Critical K) (et : tau K = tau (shortModel G t u v w))
    (hs : S ∈ comps K) (tk : ({t,u,v} : Finset α) ∈ S)
    (hp : Maximizing S S P) (hb : b ∈ P) (tb : ({t,u,v} : Finset α) ∈ b.1)
    (bd : 2 * value unitCost S - (amount S P : ℤ) ≤ 2)
    (tie : 2 * value unitCost S - (amount S P : ℤ) = 2 →
      ∀ c ∈ P, score S c.1 c.2 = 2) :
    r ∉ b.2 ∧ w ∉ verts b.1 ∧ ∀ e ∈ G.erase {u,v,w}, ¬ Disjoint e b.2 → e ∈ b.1 := by
  let Q := P.erase b
  have hs' := (isClosedIn_of_mem_comps hs).1.trans hk
  have vb := hp.1.1 _ hb
  obtain ⟨ub,vb',_⟩ := a.term.tab_points hs' vb tb
  have hd : Disjoint b.2 (Q.biUnion Prod.snd) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨c,hc,ic⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (hp.1.2 hb (mem_of_mem_erase hc) (mem_erase.mp hc).1.symm) hi ic
  have fam : Family S S Q := ⟨fun _ hc => hp.1.1 _ (mem_of_mem_erase hc),
    hp.1.2.subset (coe_subset.mpr (erase_subset b P))⟩
  have no : ∀ c ∈ Q, ({t,u,v} : Finset α) ∉ c.1 := by
    intro c hc tc
    exact disjoint_left.mp hd ub (mem_biUnion.mpr ⟨c,hc,(a.term.tab_points hs'
      (fam.1 c hc) tc).1⟩)
  have amt : amount S P = score S b.1 b.2 + amount S Q := by
    unfold amount total Q;rw [← add_sum_erase _ _ hb]
  have sb : score S b.1 b.2 ≤ 2 := Nat.sub_le _ _
  obtain ⟨eq,hw,hr,hj⟩ := (a.balance h z hk ck et hs tk fam no).2
    (disjoint_left.mp hd ub) (disjoint_left.mp hd vb') (by omega)
  have all := tie (by omega)
  have intact := all _ hb
  have away : ∀ i ∈ sideVerts K S ∪ Q.biUnion Prod.snd, i ∉ b.2 := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact fun ib => disjoint_left.mp (side_disjoint hs) hi (vb.support ib)
    exact disjoint_right.mp hd hi
  refine ⟨away _ hr,?_,?_⟩
  · rcases mem_union.mp hw with hw|hw
    · exact fun wb => disjoint_left.mp (side_disjoint hs) hw (verts_mono vb.2.1 wb)
    obtain ⟨c,hc,wc⟩ := mem_biUnion.mp hw
    exact a.term.tab_fresh h.cl.1 hs' vb (fam.1 _ hc) (all _ (mem_of_mem_erase hc))
      (hp.1.2 hb (mem_of_mem_erase hc) (mem_erase.mp hc).1.symm) wc
  intro e he hit
  obtain ⟨i,ie,ib⟩ := not_disjoint_iff.mp hit
  have ek : e ∈ K := by
    by_contra n
    exact away i (hj (mem_verts_of_mem (mem_sdiff.mpr ⟨he,n⟩) ie)) ib
  have es := (isClosedIn_of_mem_comps hs).2 _ ek
    (not_disjoint_iff.mpr ⟨i,ie,vb.support ib⟩)
  exact (vb.intact_iff intact es).mpr hit

theorem Short.impossible (a : Short H G f l x y t u v w r s)
    (h : FirstQ H) (z : Blank H) : False := by
  obtain ⟨K,hk,et,ck⟩ := reduce_critical a.cl.1.edges_nonempty
  have kn := (a.cl.1.mono hk).edges_nonempty
  obtain ⟨S,hs,tk⟩ := mem_biUnion.mp (show ({t,u,v} : Finset α) ∈ (comps K).biUnion id by
    rw [biUnion_comps kn];exact a.retained K hk et)
  change ({t,u,v} : Finset α) ∈ S at tk
  have sk := (isClosedIn_of_mem_comps hs).1.trans hk
  have core := (ClassRestriction sk).mp (h.smaller _ a.cl a.small S sk
    (ck.component kn hs) (component_connected kn hs))
  obtain ⟨P,hp⟩ := exists_maximizing S S
  have nc : ¬ Compatible S := by
    apply leaf_not_compatible tk (mem_insert_self _ _)
      (a.cl.1.1.card3 _ (sk tk))
    intro e he te
    exact (mem_insert.mp (sk he)).resolve_right fun hi =>
      disjoint_left.mp a.term.data.fresh (mem_verts_of_mem (mem_of_mem_erase hi) te) (by simp)
  obtain ⟨bd,tie⟩ := core P hp
  have up := bd.resolve_right (fun c => nc c.2.2)
  unfold excess at up tie
  have useT : ∃ b ∈ P, ({t,u,v} : Finset α) ∈ b.1 := by
    by_contra! no
    have := (a.balance h z hk ck et hs tk hp.1 no).1
    omega
  obtain ⟨b,hb,tb⟩ := useT
  have vb := hp.1.1 _ hb
  obtain ⟨ub,vb',_⟩ := a.term.tab_points sk vb tb
  obtain ⟨nr,nw,rest⟩ := a.saturated h z hk ck et hs tk hp hb tb up tie
  have em : shortModel G t v u w = shortModel G t u v w := by
    rw [shortModel,shortModel,pair_comm v u,insert_comm v u]
  have ns := (a.symm.saturated h z (K := K) (by rwa [em]) ck (by rwa [em]) hs
    (by rwa [pair_comm v u]) hp hb (by rwa [pair_comm v u]) up tie).1
  have fresh : b.2 ⊆ verts G := by
    intro i hi
    obtain ⟨e,he,ie⟩ := in_verts_iff.mp (vb.support hi)
    rcases mem_insert.mp (sk he) with rfl|he
    · exact mem_verts_of_mem a.edge (by
        have := a.term.tab_absent sk vb
        simp only [mem_insert,mem_singleton] at ie ⊢;grind)
    exact mem_verts_of_mem (mem_of_mem_erase he) ie
  have nx : x ∉ b.2 := fun hh => disjoint_left.mp a.term.data.fresh (fresh hh) (by simp)
  have ny : y ∉ b.2 := fun hh => disjoint_left.mp a.term.data.fresh (fresh hh) (by simp)
  apply a.term.restore_tab h.cl.1 (h.three_contacts z) a.edge rfl sk vb tb nw rest
  · rw [a.left]
    have q := tri_load x u r b.2
    simpa [hitCost,nx,nr,ub] using q
  rw [a.right]
  have q := tri_load y v s b.2
  simpa [hitCost,ny,ns,vb'] using q

end JSP621.Score
