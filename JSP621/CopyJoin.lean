module
public import JSP621.CopyAnchor
public import JSP621.CopyChart
public import JSP621.CopyClass
public import JSP621.CopyFacts

/-! Applying the finite overlap check on arbitrary vertex types. The
second copy needs no labeling hypothesis. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Obstruction.Overlap
variable {α : Type*} [DecidableEq α] {A B U : System α} {T : Finset α}
  {L : System ℕ} {r : Finset ℕ} {f : ℕ → α}

theorem Label.no_witness (d : Label L U f) (hr : r ∈ L)
    (ok : ClassQ (U.erase (r.image f))) (w : witness (L.erase r)) : False := by
  obtain ⟨v,-,ev⟩ := w
  have bad : ∀ S ∈ ({five,six} : Finset (System ℕ)), embeds S v (L.erase r) → False := by
    intro S hs em
    let R := S.image (image (Block.vertex v))
    have sub : R ⊆ L.erase r := em.2
    have c : Copy R := ⟨S,hs,Block.vertex v,fun i hi j hj => em.1 i hi j hj,rfl⟩
    have m := d.sub (sub.trans (erase_subset _ _))
    apply (c.image m).not_class _ ok
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨ne,sl⟩ := mem_erase.mp (sub hs)
    exact mem_erase.mpr ⟨fun eq => ne (d.edge_inj sl hr eq),d.edge sl⟩
  exact ev.elim (bad _ (by simp : five ∈ ({five,six} : Finset (System ℕ))))
    (bad _ (by simp : six ∈ ({five,six} : Finset (System ℕ))))

theorem Copy.join_range (a : Copy A) (b : Copy B) (ha : T ∈ A) (hb : T ∈ B)
    (hl : IsL3 (A ∪ B)) (ht : ∀ x ∈ T, deg (A ∪ B) x ≤ 3)
    (hg : (verts (A ∪ B)).card = (A ∪ B).card + 1)
    (avoid : ∀ v, 4 ≤ deg (A ∪ B) v → ∃ W ⊆ del (A ∪ B) {v}, Copy W) :
    (∀ v, deg (A ∪ B) v ≤ 3) ∧ 2 ≤ (A ∩ B).card ∧ (A ∪ B).card ≤ 9 := by
  have lim := size_bound ha hb hl ht (a.load ha) (b.load hb)
  have aux : ∀ i ∈ verts (A ∪ B), 2 ≤ deg (A ∪ B) i := by
    rw [verts_union]
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (a.low _ h).trans (E757.deg_mono subset_union_left i)
    exact (b.low _ h).trans (E757.deg_mono subset_union_right i)
  have mx : ∀ v, deg (A ∪ B) v ≤ 3 := by
    apply subcubic hl lim hg aux
    intro v hv
    obtain ⟨W,sw,w⟩ := avoid v hv
    exact ⟨W,sw,by have := w.count;omega,w.gap⟩
  exact ⟨mx,shared_edges ha hb (hl.card3 T (mem_union_left _ ha)) a.gap b.gap hg a.low b.low mx,lim⟩

theorem Copy.join_K (a : Copy A) (b : Copy B) (ha : T ∈ A) (hb : T ∈ B)
    (hl : IsL3 (A ∪ B)) (ht : ∀ x ∈ T, deg (A ∪ B) x ≤ 3)
    (hg : (verts (A ∪ B)).card = (A ∪ B).card + 1)
    (avoid : ∀ v, 4 ≤ deg (A ∪ B) v → ∃ W ⊆ del (A ∪ B) {v}, Copy W)
    (ord : B.card ≤ A.card) (ok : ClassQ ((A ∪ B).erase T)) :
    ∃ f : ℕ → α, Label K (A ∪ B) f := by
  obtain ⟨mx,share,lim⟩ := a.join_range b ha hb hl ht hg avoid
  obtain ⟨S,hs,r,hr,anchor,g,d,gt⟩ := a.anchor ha
  have extra : ∃ y : Fin 3, (A ∪ B).card = A.card + y.val + 1 := by
    have pts := card_le_card (verts_mono (subset_union_left (s₂:=B) (s₁:=A)))
    have := a.gap
    have := card_union_add_card_inter A B
    have := a.count
    have := b.count
    refine ⟨⟨(A ∪ B).card - A.card - 1,by omega⟩,?_⟩
    simp only
    omega
  obtain ⟨y,hy⟩ := extra
  have tab : ∀ S ∈ ({five,six} : Finset (System ℕ)), ∀ y : Fin 3,
      (S.biUnion id ∩ fresh y).card = 0 ∧ (fresh y).card = y.val := by decide +kernel
  obtain ⟨dis,count⟩ := tab _ hs y
  obtain ⟨D,f,ds,db,du,pts,same⟩ := d.extend (B:=B) (W:=fresh y)
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp dis))
    (by rw [count,d.points,a.gap,hg];omega)
  have rt : r.image f = T :=
    (image_congr (fun _ hi => same _ (mem_verts_of_mem hr hi))).trans gt
  have hd : r ∈ D := by
    have mem := (show r.image f ∈ B by rw [rt];exact hb)
    rw [← db.eq] at mem
    obtain ⟨e,he,eq⟩ := mem_image.mp mem
    exact du.edge_inj (mem_union_right _ he) (mem_union_left _ hr) eq ▸ he
  have low : ∀ i, deg (S ∪ D) i ≤ 3 := by
    intro i
    by_contra! high
    have iv := mem_verts_of_deg_pos (show 0 < deg (S ∪ D) i by omega)
    exact high.not_ge ((du.degree iv).le.trans (mx _))
  have gap : (verts (S ∪ D)).card = (S ∪ D).card + 1 := by rw [du.points,du.card,hg]
  have sz : 5 ≤ D.card ∧ D.card ≤ S.card := by
    rw [ds.card,db.card]
    exact ⟨by have := b.count;omega,ord⟩
  have lab : ∀ z : Fin 3, (S ∪ D).card = S.card + z.val + 1 →
      verts (S ∪ D) = verts S ∪ fresh z := by
    intro z hz
    rw [du.card,ds.card] at hz
    exact (show y = z from Fin.ext (by omega)) ▸ pts
  rcases normalized anchor hd (db.shape b) sz (db.load b hd) (du.linear hl) (fun i _ => low i)
      gap (fun i hi => by have := low i;omega) lab with eq|wit
  · exact ⟨f,eq ▸ du⟩
  exact (du.no_witness (mem_union_left _ hr) (by rw [rt];exact ok) wit).elim

end JSP621.Score
