module
public import JSP621.LeafPair

/-! Liu §8 in the ordinary class, without introducing any two-edge.
Both one-arm extensions are themselves critical and connected. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G : System α} {x y t : α} {f l : Finset α}

structure Terminal (H G : System α) (f l : Finset α) (x y t : α) : Prop where
  data : Leaf.Data G f l x y t
  shape : H = Leaf.swap G f l x y t
  edge_count : H.card = G.card + 3
  support : {t,x,y} ∪ verts G ⊆ verts H
  cost : tau H = tau G + 2
  val : -4 ≤ value unitCost G
  left : Critical (insert f G) ∧ Connected (insert f G) ∧ value unitCost (insert f G) = 1
  right : Critical (insert l G) ∧ Connected (insert l G) ∧ value unitCost (insert l G) = 1

private theorem arm_at (ha : InA H) (he : ({t,x,y} : Finset α) ∈ H)
    (dx : deg H x = 2) :
    ∃ f ∈ H, f ∩ {t,x,y} = {x} ∧ f ≠ {t,x,y} ∧
      ∀ e ∈ H, x ∈ e → e = {t,x,y} ∨ e = f := by
  let A := H.filter (x ∈ ·)
  let B : Finset α := {t,x,y}
  have hb : B ∈ A := mem_filter.mpr ⟨he,by simp [B]⟩
  have size : A.card = 2 := dx
  obtain ⟨f,hf⟩ := card_eq_one.mp (show (A.erase B).card = 1 by
    rw [card_erase_of_mem hb,size])
  obtain ⟨ne,h⟩ := mem_erase.mp (hf.symm ▸ mem_singleton_self f : f ∈ A.erase B)
  obtain ⟨hm,hx⟩ := mem_filter.mp h
  have hl := ha.1.linear _ hm _ he ne
  refine ⟨f,hm,eq_of_subset_of_card_le ?_ ?_ |>.symm,ne,?_⟩
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,by simp⟩)
  · rw [card_singleton];exact hl
  intro e he' hex
  by_cases h : e = B
  · exact Or.inl h
  exact Or.inr (mem_singleton.mp (hf ▸ (mem_erase.mpr ⟨h,mem_filter.mpr ⟨he',hex⟩⟩ :
    e ∈ A.erase B)))

private theorem arm_drop (cr : Critical (insert f G)) (hn : ∀ e ∈ G, e.Nonempty)
    (hx : x ∈ f) (hne : f ∉ G) :
    tau (insert f G) = tau G + 1 ∧ ∀ z ∈ f, ¬ Available G z := by
  have hs := cr f (mem_insert_self _ _)
  rw [erase_insert hne] at hs
  obtain ⟨U,hu,_⟩ := exists_tauSet hn
  have htr : IsTransversal (insert f G) (insert x U) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨x,mem_inter.mpr ⟨hx,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hu.1 e he
  have := tau_le_card htr
  have := card_insert_le x U
  have := hu.2
  refine ⟨by omega,?_⟩
  rintro z hz ⟨T,ht,hzT⟩
  have tr : IsTransversal (insert f G) T := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨z,mem_inter.mpr ⟨hz,hzT⟩⟩
    exact ht.1 _ he
  exact hs.not_ge ((tau_le_card tr).trans ht.2.le)

theorem FirstQ.terminal (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (he : ({t,x,y} : Finset α) ∈ H) (dt : deg H t = 1) :
    ∃ G f l, Terminal H G f l x y t := by
  have ha := h.cl.1
  have n := ha.1.card3 _ he
  have tx : t ≠ x := by rintro rfl; rw [insert_idem] at n; have := card_insert_le t ({y} : Finset α); rw [card_singleton] at this; omega
  have ty : t ≠ y := by rintro rfl; rw [pair_comm x t,insert_idem] at n; have := card_insert_le t ({x} : Finset α); rw [card_singleton] at this; omega
  have xy : x ≠ y := by rintro rfl; rw [insert_eq_of_mem (mem_singleton_self x)] at n; have := card_insert_le t ({x} : Finset α); rw [card_singleton] at this; omega
  have et : t ∈ ({t,x,y} : Finset α) := by simp
  have ex : x ∈ ({t,x,y} : Finset α) := by simp
  have ey : y ∈ ({t,x,y} : Finset α) := by simp
  have dx := h.leaf_neighbor z eq he et dt ex tx
  have dy := h.leaf_neighbor z eq he et dt ey ty
  obtain ⟨_,_,cx,ox,vx,px⟩ := h.leaf_delete z eq he et dt (mem_verts_of_mem he ex)
    dx.ge (leaf_incomp dt he et ex tx)
  obtain ⟨_,_,cy,oy,vy,py⟩ := h.leaf_delete z eq he et dt (mem_verts_of_mem he ey)
    dy.ge (leaf_incomp dt he et ey ty)
  obtain ⟨f,hf,ifx,nf,af⟩ := arm_at ha he dx
  obtain ⟨l,hl,ily,nl,al⟩ := arm_at (t := t) (y := x) ha (by rwa [pair_comm y x]) dy
  rw [pair_comm y x] at ily nl al
  let B : Finset α := {t,x,y}
  let G := del H B
  have dg : Disjoint (verts G) B := disjoint_verts_del _ _
  have xf : x ∈ f := (mem_inter.mp (ifx.symm ▸ mem_singleton_self x : x ∈ f ∩ B)).1
  have yl : y ∈ l := (mem_inter.mp (ily.symm ▸ mem_singleton_self y : y ∈ l ∩ B)).1
  have nx : x ∉ l := fun hm => xy (mem_singleton.mp (ily ▸ mem_inter.mpr ⟨hm,ex⟩))
  have ny : y ∉ f := fun hm => xy.symm (mem_singleton.mp (ifx ▸ mem_inter.mpr ⟨hm,ey⟩))
  have fk : f ∉ G := fun hm => disjoint_left.mp dg (mem_verts_of_mem hm xf) ex
  have lk : l ∉ G := fun hm => disjoint_left.mp dg (mem_verts_of_mem hm yl) ey
  have part : H = Leaf.swap G f l x y t := by
    refine Subset.antisymm ?_ (insert_subset he (insert_subset hf (insert_subset hl (del_subset _ _))))
    intro e hm
    by_cases i : e = B
    · exact mem_insert.mpr (Or.inl i)
    apply mem_insert_of_mem
    by_cases j : x ∈ e
    · exact mem_insert.mpr (Or.inl ((af _ hm j).resolve_left i))
    apply mem_insert_of_mem
    by_cases k : y ∈ e
    · exact mem_insert.mpr (Or.inl ((al _ hm k).resolve_left i))
    have m : t ∉ e := fun ht => i (leaf_only dt he et hm ht)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hm,by simp [B,disjoint_insert_right,m,j,k]⟩)
  have calcDel : ∀ w ∈ B, ∀ a b : Finset α, w ∈ a → w ∉ b → b ∈ H →
      H = Leaf.swap G a b x y t → del H {w} = insert b G := by
    intro w hw a b wa wb bh sh
    refine Subset.antisymm ?_ (insert_subset (mem_del_of_not_mem bh wb) ?_)
    · intro d hd
      obtain ⟨hd,dis⟩ := mem_filter.mp hd
      rw [sh,Leaf.swap,mem_insert,mem_insert] at hd
      have no : w ∉ d := fun hh => disjoint_left.mp dis hh (by simp)
      exact (hd.resolve_left (fun hh => no (hh.symm ▸ hw))).resolve_left (fun hh => no (hh.symm ▸ wa))
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.mono_right
      (singleton_subset_iff.mpr hw)⟩
  have dl := calcDel x ex f l xf nx hl part
  have df := calcDel y ey l f yl ny hf (by rw [part];unfold Leaf.swap;rw [insert_comm l f])
  rw [dl] at cx ox vx px
  rw [df] at cy oy vy py
  have gn := (ha.mono (del_subset H B)).edges_nonempty
  obtain ⟨_,mf⟩ := arm_drop cy gn xf fk
  obtain ⟨_,ml⟩ := arm_drop cx gn yl lk
  have data : Leaf.Data G f l x y t :=
    ⟨xy,tx,ty,dg,ifx,ily,fun w hw => (mem_union.mp hw).elim (mf w) (ml w)⟩
  have cost := data.tau_swap gn
  rw [← part] at cost
  have m : H.card = G.card + 3 := by
    have := card_eq_card_del_add_deg H x
    rw [dl,card_insert_of_notMem lk] at this
    omega
  have vt : B ⊆ verts H := fun _ hm => mem_verts_of_mem he hm
  have sv : B ∪ verts G ⊆ verts H := union_subset vt (verts_mono (del_subset _ _))
  have vc := card_le_card sv
  rw [card_union_of_disjoint dg.symm] at vc
  change B.card = 3 at n
  refine ⟨G,f,l,data,part,m,sv,cost,?_,⟨cy,oy,py⟩,cx,ox,px⟩
  rw [ordinary_value] at eq ⊢
  omega
end JSP621.Score
