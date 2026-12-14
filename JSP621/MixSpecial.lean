module
public import JSP621.MixDense
public import JSP621.MixChoice
public import JSP621.IntactOverlap
public import JSP621.TriangleBound

/-! A dense special component is subdivided inside one of its
shields. Sparse components use ordinary induction immediately. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K G L M : System α} {a b c : Occ α}
  {P Q : Finset (Occ α)} {T e : Finset α} {z t w : α}

theorem Valid.subdivision (ha : Valid H H a) (hd : Disjoint a.2 (verts L))
    (he : e ∈ L) (size : e.card = 3) :
    ∃ g : Fin 6 → α, Function.Injective g ∧ Triangle.tip g = e ∧
      Disjoint (Triangle.row g) (verts L) := by
  obtain ⟨_,_,k,f,hf,_,hi⟩ := ha
  obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp size
  let g : Fin 6 → α := ![f 3,f 4,f 5,x,y,z]
  have tip : Triangle.tip g = e := by
    rw [eq]
    simp only [Triangle.tip,image_insert,image_singleton]
    rfl
  have row : Triangle.row g = ({3,4,5} : Finset ℕ).image f := by
    simp only [Triangle.row,image_insert,image_singleton]
    rfl
  have inj := hf.mono (coe_subset.mpr (by decide : ({3,4,5} : Finset ℕ) ⊆ Block.ends ∪ interior))
  have count : (Triangle.row g).card = 3 := by rw [row,card_image_of_injOn inj];decide
  have sub : Triangle.row g ⊆ a.2 := by rw [row,hi];exact image_mono _ (by decide)
  have out := hd.mono_left sub
  have dis := out.mono_right (show e ⊆ verts L from fun _ hx => mem_verts_of_mem he hx)
  have eq' : (univ.image g).card = (univ : Finset (Fin 6)).card := by
    rw [show (univ : Finset (Fin 6)) = {0,1,2} ∪ {3,4,5} by decide,image_union]
    change (Triangle.row g ∪ Triangle.tip g).card = _
    rw [tip,card_union_of_disjoint dis,count,size]
    decide
  exact ⟨g,fun _ _ h => injOn_of_card_image_eq eq' (mem_univ _) (mem_univ _) h,tip,out⟩

theorem Shield.special (l : Shield K Q b z w) (r : Shield K Q c t w)
    (dis : Disjoint b.2 c.2) (cls : ClassQ K) (ck : Critical K)
    (first : FirstQ M) (sg : G ⊆ K)
    (va : Valid H H a) (sep : Disjoint a.2 (verts L))
    (sub : L ⊆ insert {w,z,t} G) (has : ({w,z,t} : Finset α) ∈ L)
    (cr : Critical L) (co : Connected L) (small : size L + 5 < size M) :
    ∃ P, Family G L P ∧ (gap L P ≤ 4 ∨ gap L P ≤ 6 ∧ P = ∅) := by
  let T : Finset α := {w,z,t}
  have cl := l.close r dis cls sg
  have hl : InA L ∧ QFree L := ⟨cl.1.mono sub,cl.2.mono sub⟩
  have sup : L ⊆ insert T K := sub.trans (insert_subset_insert _ sg)
  have nw : w ∈ T := by simp [T]
  have nz : z ∈ T := by simp [T]
  have nt : t ∈ T := by simp [T]
  have out : T ∉ K := fun h => l.outside (l.stop _ h nz nw)
  by_cases sparse : Sparse L
  · obtain ⟨P,hp⟩ := exists_maximizing L L
    obtain ⟨R,hr⟩ := exists_maximizing G L
    have core := first.smaller L ⟨hl.1,sparse,hl.2⟩ (by omega) L (Subset.refl _) cr co
    have le := forget_amount (fun _ h => (hl.1.1.card3 _ h).le) hp.1 hr
    have count : (L \ G).card ≤ 1 := by
      apply le_trans (card_le_card ?_) (card_singleton T).le
      intro f hf
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hf
      exact mem_singleton.mpr ((mem_insert.mp (sub hm)).resolve_right hn)
    refine ⟨R,hr.1,Or.inl ?_⟩
    unfold gap excess
    rcases (core P hp).1 with h|⟨h,_,_⟩
    · unfold excess at h
      omega
    omega
  have full : ∀ {d p}, Shield K Q d p w → p ∈ T → Valid L L d := by
    intro d p sh ph
    obtain ⟨_,_,dd⟩ := sh.contact
    have hs : d.1 ⊆ L := by
      intro e he
      by_contra hn
      have cls' := sh.fix cls ph nw sup hl he
      rw [erase_eq_of_notMem hn] at cls'
      exact sparse cls'.2.1
    exact ⟨hs,hs,dd.valid.2.2⟩
  have vb := full l nz
  have vc := full r nt
  obtain ⟨j,v,d,bad⟩ := l.hard
  have con : ∀ p ∈ T, p ∈ b.2 → p = z := by
    intro p hp hp'
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl|h|rfl
    · exact (l.outside hp').elim
    · exact h
    exact (disjoint_left.mp dis hp' r.inside).elim
  obtain ⟨e,he,no⟩ := d.choice ck cls.1.edges_nonempty l.inside bad con sup vb.2.1
  have hem := vb.2.1 he
  obtain ⟨g,hg,tip,hd⟩ := va.subdivision sep hem (hl.1.1.card3 _ hem)
  subst e
  have clean := l.fix cls nz nw sup hl he
  refine Triangle.bound first hg hd hem hl.1 co cr clean no small sub ?_
  intro k vk intact base
  have outside : T ∈ k.1 := base
  have dz : z ∉ k.2 := by
    intro hit
    have eq := vk.intact_overlap vb intact (not_disjoint_iff.mpr ⟨z,hit,l.inside⟩)
    exact out (d.valid.2.1 (eq ▸ outside))
  have dt : t ∉ k.2 := by
    intro hit
    have eq := vk.intact_overlap vc intact (not_disjoint_iff.mpr ⟨t,hit,r.inside⟩)
    obtain ⟨_,_,dd⟩ := r.contact
    exact out (dd.valid.2.1 (eq ▸ outside))
  have h3 : ∀ e ∈ L, e.card ≤ 3 := fun _ h => (hl.1.1.card3 _ h).le
  have eq := vk.one_outside h3 outside nz dz nt dt
  exact disjoint_left.mp dis l.inside (eq.symm ▸ r.inside)

end JSP621.Score
