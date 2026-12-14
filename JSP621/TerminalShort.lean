module
public import JSP621.TerminalShortBase

/-!
A terminal pair on an edge of G must use opposite arms by linearity.
Replace the third point by t. Any minimum of the new system yields a
cover of G through an unavailable point, hence costs one more.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G : System α} {f l e : Finset α}
  {x y t u v w : α}

theorem Terminal.short_labels (a : Terminal H G f l x y t) (hl : IsL3 H)
    (he : e ∈ G) (pair : 2 ≤ (e ∩ terminals f l x y).card) :
    ∃ u v w r s, e = {u,v,w} ∧ f = {x,u,r} ∧ l = {y,v,s} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have sub := a.sub.2.2
  have nx : x ∉ e := fun hx => disjoint_left.mp a.data.fresh (mem_verts_of_mem he hx) (by simp)
  have ny : y ∉ e := fun hy => disjoint_left.mp a.data.fresh (mem_verts_of_mem he hy) (by simp)
  have ef := hl.linear _ (sub he) f a.sub.1 (fun eq => nx (eq.symm ▸ a.data.xf))
  have el := hl.linear _ (sub he) l a.sub.2.1 (fun eq => ny (eq.symm ▸ a.data.yl))
  have choose : ∃ u ∈ e, ∃ v ∈ e, u ∈ f ∧ v ∈ l ∧ u ≠ v := by
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp pair
    obtain ⟨pe,p⟩ := mem_inter.mp hp
    obtain ⟨qe,q⟩ := mem_inter.mp hq
    rcases mem_union.mp p with pf|pl <;> rcases mem_union.mp q with qf|ql
    · exact (pq (card_le_one.mp ef _ (mem_inter.mpr ⟨pe,mem_of_mem_erase pf⟩)
        _ (mem_inter.mpr ⟨qe,mem_of_mem_erase qf⟩))).elim
    · exact ⟨_,pe,_,qe,mem_of_mem_erase pf,mem_of_mem_erase ql,pq⟩
    · exact ⟨_,qe,_,pe,mem_of_mem_erase qf,mem_of_mem_erase pl,pq.symm⟩
    exact (pq (card_le_one.mp el _ (mem_inter.mpr ⟨pe,mem_of_mem_erase pl⟩)
      _ (mem_inter.mpr ⟨qe,mem_of_mem_erase ql⟩))).elim
  obtain ⟨u,ue,v,ve,uf,vl,uv⟩ := choose
  obtain ⟨w,uw,vw,ew⟩ := exists_third hl (sub he) ue ve uv
  obtain ⟨r,_,_,fr⟩ := exists_third hl a.sub.1 a.data.xf uf (fun eq => nx (eq.symm ▸ ue))
  obtain ⟨s,_,_,ls⟩ := exists_third hl a.sub.2.1 a.data.yl vl (fun eq => ny (eq.symm ▸ ve))
  exact ⟨u,v,w,r,s,ew,fr,ls,uv,uw,vw⟩

theorem short_closed (cl : ClassQ G) (he : ({u,v,w} : Finset α) ∈ G)
    (fresh : t ∉ verts G) : ClassQ (shortModel G t u v w) := by
  have nt : t ∉ ({u,v,w} : Finset α) := fun h => fresh (mem_verts_of_mem he h)
  obtain ⟨uv,_,_⟩ := triple_ne cl.1.1 he
  have nf : t ∉ verts (G.erase {u,v,w}) := fun h => fresh (verts_mono (erase_subset ..) h)
  apply (cl.sub (erase_subset {u,v,w} G)).add_leaf nf (by simp)
  · rw [card_insert_of_notMem (by simp at nt; simp [nt]),card_pair uv]
  intro r hr
  have sub : r ∩ {t,u,v} ⊆ r ∩ {u,v,w} := by
    intro z hz
    obtain ⟨zr,hz⟩ := mem_inter.mp hz
    rw [mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (nf (mem_verts_of_mem hr zr)).elim
    · exact mem_inter.mpr ⟨zr,by simp⟩
    exact mem_inter.mpr ⟨zr,by simp⟩
  exact (card_le_card sub).trans (cl.1.1.linear _ (mem_of_mem_erase hr) _ he (mem_erase.mp hr).1)

theorem short_tau (cl : ClassQ G) (he : ({u,v,w} : Finset α) ∈ G)
    (fresh : t ∉ verts G) (nu : ¬ Available G u) (nv : ¬ Available G v) :
    tau (shortModel G t u v w) = tau G + 1 := by
  apply le_antisymm
  · obtain ⟨T,hT,_⟩ := exists_tauSet cl.1.edges_nonempty
    have hit : IsTransversal (shortModel G t u v w) (insert t T) := by
      intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨t,by simp⟩
      exact isTransversal_mono (subset_insert _ _) hT.1 _ (mem_of_mem_erase hf)
    exact (tau_le_card hit).trans ((card_insert_le _ _).trans (by rw [hT.2]))
  obtain ⟨U,hU,_⟩ := exists_tauSet (short_closed cl he fresh).1.edges_nonempty
  rw [← hU.2]
  by_contra! bad
  have other : ∀ f ∈ G, f ≠ {u,v,w} → (f ∩ U).Nonempty :=
    fun _ hf ne => hU.1 _ (mem_insert_of_mem (mem_erase.mpr ⟨ne,hf⟩))
  have hit : ∀ z ∈ ({u,v,w} : Finset α), z ∈ U → Available G z := by
    intro z ze zu
    have h : IsTransversal G U := by
      intro f hf
      by_cases eq : f = {u,v,w}
      · exact ⟨z,mem_inter.mpr ⟨eq.symm ▸ ze,zu⟩⟩
      exact other _ hf eq
    exact ⟨U,⟨h,le_antisymm (by omega) (tau_le_card h)⟩,zu⟩
  obtain ⟨z,hz⟩ := hU.1 _ (mem_insert_self _ _)
  obtain ⟨hz,zu⟩ := mem_inter.mp hz
  rw [mem_insert,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · have tr : IsTransversal G (insert u (U.erase z)) := by
      intro f hf
      by_cases eq : f = {u,v,w}
      · exact ⟨u,mem_inter.mpr ⟨by simp [eq],mem_insert_self _ _⟩⟩
      obtain ⟨r,hr⟩ := other _ hf eq
      obtain ⟨rf,ru⟩ := mem_inter.mp hr
      have rz : r ≠ z := fun eq => fresh (mem_verts_of_mem hf (eq ▸ rf))
      exact ⟨r,mem_inter.mpr ⟨rf,mem_insert_of_mem (mem_erase.mpr ⟨rz,ru⟩)⟩⟩
    apply nu
    refine ⟨_,⟨tr,le_antisymm ?_ (tau_le_card tr)⟩,mem_insert_self _ _⟩
    have := card_insert_le u (U.erase z)
    rw [card_erase_of_mem zu] at this
    have : 0 < U.card := card_pos.mpr ⟨z,zu⟩
    omega
  · exact nu (hit _ (by simp) zu)
  exact nv (hit _ (by simp) zu)

theorem Terminal.short_of_pair (a : Terminal H G f l x y t) (h : FirstQ H)
    (pair : ∃ e ∈ G, 2 ≤ (e ∩ terminals f l x y).card) :
    ∃ u v w r s, Short H G f l x y t u v w r s := by
  obtain ⟨e,he,wide⟩ := pair
  obtain ⟨u,v,w,r,s,rfl,fr,ls,uv,uw,vw⟩ := a.short_labels h.cl.1.1 he wide
  have fresh : t ∉ verts G := fun ht => disjoint_left.mp a.data.fresh ht (by simp)
  have cl := h.cl.sub a.sub.2.2
  have tau_eq := short_tau cl he fresh (a.data.miss u (by simp [fr]))
    (a.data.miss v (by simp [ls]))
  have sup : verts (shortModel G t u v w) ⊆ insert t (verts G) := by
    rw [shortModel,verts_insert]
    refine union_subset (insert_subset (mem_insert_self _ _) ?_)
      ((verts_mono (erase_subset ..)).trans (subset_insert _ _))
    exact insert_subset (mem_insert_of_mem (mem_verts_of_mem he (by simp)))
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_verts_of_mem he (by simp))))
  have edges : (shortModel G t u v w).card ≤ G.card := by
    have := card_insert_le ({t,u,v} : Finset α) (G.erase {u,v,w})
    have := card_pos.mpr (show G.Nonempty from ⟨_,he⟩)
    unfold shortModel
    rw [card_erase_of_mem he] at *
    omega
  have nv := (card_le_card sup).trans (card_insert_le _ _)
  refine ⟨u,v,w,r,s,a,he,fr,ls,uv,uw,vw,short_closed cl he fresh,?_,tau_eq,?_,?_⟩
  · unfold size
    have := card_le_card (verts_mono a.sub.2.2)
    have := a.edge_count
    omega
  · have val := a.val
    rw [ordinary_value] at val ⊢
    omega
  intro K hk eq
  by_contra no
  have sub : K ⊆ G := by
    intro f hf
    exact mem_of_mem_erase ((mem_insert.mp (hk hf)).resolve_left (fun e => no (e ▸ hf)))
  have := tau_mono cl.1.edges_nonempty sub
  omega

theorem Terminal.short (a : Terminal H G f l x y t) (h : FirstQ H)
    (_z : Blank H) (_eq : value unitCost H = 2)
    (pair : ∃ e ∈ G, 2 ≤ (e ∩ terminals f l x y).card) :
    ∃ u v w r s, Short H G f l x y t u v w r s := a.short_of_pair h pair

end JSP621.Score
