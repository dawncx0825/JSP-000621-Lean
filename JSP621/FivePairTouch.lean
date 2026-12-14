module
public import JSP621.FivePairTable
public import JSP621.FiveExterior

/-! A block touching the three new triples uses the low row and
the pair triple. Two of its interior points each need another
incident old edge, on distinct edges by linearity. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A K : System α} {g : ℕ → α} {w u v : α} {b : Occ α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "V" => insert (g 0) (insert (g 1) (Singleton.singleton (g 2) : Finset α))
local notation "L" => insert (g 6) (insert (g 4) (Singleton.singleton (g 5) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
variable (a : FiveFrame N A g) (hw : w ∉ verts A)
include a hw

theorem pair_load : (∀ i ∈ V, deg M i ≤ 2) ∧ (∀ i ∈ L, deg M i ≤ 2) ∧
    deg M (g 6) ≤ 1 ∧ deg M (g 3) ≤ 1 ∧
    (∀ e ∈ M, g 0 ∈ e → e = V ∨ e = Q) ∧ w ∉ V := by
  have one : ∀ i ∈ seven, deg D (g i) ≤ 1 := by
    intro i hi
    by_cases ir : i ∈ rim
    · exact (E757.deg_mono (del_subset _ _) _).trans (a.arm_deg ir).le
    have s : i = 6 := by
      have : seven \ rim = {6} := by decide
      exact mem_singleton.mp (this ▸ mem_sdiff.mpr ⟨hi,ir⟩)
    subst i
    have h : (D).filter (g 6 ∈ ·) = ∅ := eq_empty_of_forall_notMem fun _ he =>
      a.no_hub (mem_filter.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2
    unfold deg
    rw [h,card_empty]
    decide
  have dis : ∀ i ∈ seven, ∀ j ∈ seven, g i = g j ↔ i = j :=
    fun _ hi _ hj => ⟨a.inj hi hj,congrArg g⟩
  have vin : ∀ i ∈ seven, g i ∈ V ↔ i ∈ ({0,1,2} : Finset ℕ) := by
    intro i hi
    simp only [mem_insert,mem_singleton,dis i hi 0 (by decide),dis i hi 1 (by decide),
      dis i hi 2 (by decide)]
  have lin : ∀ i ∈ seven, g i ∈ L ↔ i ∈ ({6,4,5} : Finset ℕ) := by
    intro i hi
    simp only [mem_insert,mem_singleton,dis i hi 6 (by decide),dis i hi 4 (by decide),
      dis i hi 5 (by decide)]
  have qin : ∀ i ∈ seven, g i ∈ Q ↔ i ∈ ({3,0} : Finset ℕ) := by
    intro i hi
    have no : g i ≠ w := fun e => hw (e ▸ a.label.vertex
      (by rw [show verts five = seven by decide]; exact hi))
    simp only [mem_insert,mem_singleton,dis i hi 3 (by decide),dis i hi 0 (by decide),no,or_false]
  have z : ∀ e ∈ M, g 0 ∈ e → e = V ∨ e = Q := by
    intro e he ge
    simp only [pair,mem_insert] at he
    rcases he with rfl|rfl|rfl|he
    · exact Or.inl rfl
    · exact (absurd ((lin 0 (by decide)).mp ge) (by decide))
    · exact Or.inr rfl
    exact (disjoint_left.mp (mem_filter.mp he).2 ge (by simp)).elim
  have three : deg M (g 3) ≤ 1 := by
    have s : (M).filter (g 3 ∈ ·) ⊆ {Q} := by
      intro e he
      obtain ⟨he,ge⟩ := mem_filter.mp he
      simp only [pair,mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact absurd ((vin 3 (by decide)).mp ge) (by decide)
      · exact absurd ((lin 3 (by decide)).mp ge) (by decide)
      · simp
      exact (disjoint_left.mp (mem_filter.mp he).2 ge (by simp)).elim
    exact (card_le_card s).trans (card_singleton _).le
  have six : deg M (g 6) ≤ 1 := by
    have s : (M).filter (g 6 ∈ ·) ⊆ {L} := by
      intro e he
      obtain ⟨he,ge⟩ := mem_filter.mp he
      simp only [pair,mem_insert] at he
      rcases he with rfl|rfl|rfl|he
      · exact absurd ((vin 6 (by decide)).mp ge) (by decide)
      · simp
      · exact absurd ((qin 6 (by decide)).mp ge) (by decide)
      exact (a.no_hub (mem_filter.mp he).1 ge).elim
    exact (card_le_card s).trans (card_singleton _).le
  have small : ∀ i ∈ seven, i ≠ 0 → i ≠ 3 → deg M (g i) ≤ 2 := by
    intro i hi i0 i3
    have nq : g i ∉ Q := fun h => by simpa [i3,i0] using (qin _ hi).mp h
    have alt : g i ∉ V ∨ g i ∉ L := by
      rw [vin i hi,lin i hi]
      by_contra! no
      exact disjoint_left.mp (by decide : Disjoint ({0,1,2} : Finset ℕ) {6,4,5}) no.1 no.2
    have sub : ∃ e, (M).filter (g i ∈ ·) ⊆ insert e ((D).filter (g i ∈ ·)) := by
      rcases alt with nv|nl
      · refine ⟨L,fun j hj => ?_⟩
        simp only [mem_filter,pair,mem_insert] at hj ⊢
        grind only
      refine ⟨V,fun j hj => ?_⟩
      simp only [mem_filter,pair,mem_insert] at hj ⊢
      grind only
    obtain ⟨e,s⟩ := sub
    exact ((card_le_card s).trans (card_insert_le _ _)).trans (Nat.add_le_add_right (one _ hi) 1)
  refine ⟨?_,?_,six,three,z,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · have sub : (M).filter (g 0 ∈ ·) ⊆ {V,Q} := by
        intro e he
        simpa using z _ (mem_filter.mp he).1 (mem_filter.mp he).2
      exact ((card_le_card sub).trans (card_insert_le _ _)).trans (by simp)
    · exact small _ (by decide) (by decide) (by decide)
    exact small _ (by decide) (by decide) (by decide)
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact small _ (by decide) (by decide) (by decide)
  intro hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl <;> exact hw (a.label.vertex (by decide))

private theorem both (vb : Valid M M b) (touch : ¬ b.1 ⊆ D) :
    V ∈ b.1 ∧ Q ∈ b.1 ∧ L ∉ b.1 := by
  obtain ⟨low,low',six,three,only,_⟩ := pair_load a hw
  have off : L ∉ b.1 := by
    intro h
    have := (low_row vb h (fun _ hi => (E757.deg_mono vb.1 _).trans (low' _ hi))
      _ (mem_insert_self _ _)).2.trans ((E757.deg_mono vb.1 _).trans six)
    omega
  have hit : V ∈ b.1 ∨ Q ∈ b.1 := by
    obtain ⟨e,he,no⟩ := not_subset.mp touch
    have m := vb.1 he
    simp only [pair,mem_insert] at m
    rcases m with rfl|rfl|rfl|ed
    · exact Or.inl he
    · exact (off he).elim
    · exact Or.inr he
    exact (no ed).elim
  have high : 2 ≤ deg b.1 (g 0) := by
    rcases hit with bv|bq
    · exact (low_row vb bv (fun _ hi => (E757.deg_mono vb.1 _).trans (low _ hi))
        _ (mem_insert_self _ _)).2
    have va : Valid M b.1 b := ⟨vb.1,Subset.refl _,vb.2.2⟩
    have nq : g 3 ∉ b.2 := fun h => by have := (vb.degree h).trans three;omega
    have ne : g 3 ≠ g 0 := pair_ne a (by decide) (by decide) (by decide)
    apply va.degree
    by_contra nz
    have sub : Q ∩ b.2 ⊆ {w} := by
      intro x hx
      simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
      grind only
    have := (vb.two_inside bq).trans ((card_le_card sub).trans (card_singleton _).le)
    omega
  have sub : b.1.filter (g 0 ∈ ·) ⊆ {V,Q} := by
    intro e he
    simpa using only _ (vb.1 (mem_filter.mp he).1) (mem_filter.mp he).2
  have eq := eq_of_subset_of_card_le sub ((card_insert_le _ _).trans
    (by simpa [deg] using high))
  exact ⟨(mem_filter.mp (show V ∈ b.1.filter (g 0 ∈ ·) by rw [eq];simp)).1,
    (mem_filter.mp (show Q ∈ b.1.filter (g 0 ∈ ·) by rw [eq];simp)).1,off⟩

theorem pair_touch (vb : Valid M M b) (touch : ¬ b.1 ⊆ D) : g 0 ∈ b.2 :=
  (low_row vb (both a hw vb touch).1
    (fun _ hi => (E757.deg_mono vb.1 _).trans ((pair_load a hw).1 _ hi)) _ (mem_insert_self _ _)).1

private theorem missing_edge (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (vb : Valid M M b) (touch : ¬ b.1 ⊆ D)
    {x : α} (p : sidePoint b.1 V Q w x) :
    (∀ e ∈ b.1, x ∈ e → e ∈ D) ∧ ∃ e ∈ D \ b.1, x ∈ e := by
  obtain ⟨xv,xq,dx,⟨e,eb,xe,we⟩,i,iv,j,jb,xj,ij⟩ := p
  have neq : x ≠ w := fun eq => xq (by simp [eq])
  have old : ∀ e ∈ b.1, x ∈ e → e ∈ D := by
    intro t ht xt
    have r := vb.1 ht
    simp only [pair,mem_insert] at r
    rcases r with rfl|rfl|rfl|d
    · exact (xv xt).elim
    · exact ((both a hw vb touch).2.2 ht).elim
    · exact (xq xt).elim
    exact d
  refine ⟨old,?_⟩
  have outside : x ∉ verts A := by
    intro xa
    obtain ⟨k,hk,eq⟩ := a.rim_of_external (mem_filter.mp (old e eb xe)).1 xe xa
    have sub : b.1.filter (x ∈ ·) ⊆ (N \ A).filter (g k ∈ ·) := by
      rw [eq]
      intro t ht
      obtain ⟨tb,xt⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp (old _ tb xt)).1,xt⟩
    have cnt : deg b.1 x ≤ deg (N \ A) (g k) := card_le_card sub
    rw [dx,a.arm_deg hk] at cnt
    omega
  have hi : i ∈ verts A := by
    simp only [mem_insert,mem_singleton] at iv
    rcases iv with rfl|rfl|rfl <;> exact a.label.vertex (by decide)
  have high := a.outside_high (mem_sdiff.mp (mem_filter.mp (old j jb xj)).1).1
    ⟨i,mem_inter.mpr ⟨ij,hi⟩⟩ xj outside
  obtain ⟨t,ht,nt⟩ := not_subset.mp (show ¬ N.filter (x ∈ ·) ⊆ b.1.filter (x ∈ ·) from
    fun sub => by have : deg N x ≤ deg b.1 x := card_le_card sub;omega)
  obtain ⟨tn,xt⟩ := mem_filter.mp ht
  have tb : t ∉ b.1 := fun m => nt (mem_filter.mpr ⟨m,xt⟩)
  have ta : t ∈ N \ A := mem_sdiff.mpr ⟨tn,fun m => outside (mem_verts_of_mem m xt)⟩
  have en := (mem_sdiff.mp (mem_filter.mp (old _ eb xe)).1).1
  have wt : w ∉ t := fun m => neq (card_le_one.mp
    (a.lin.linear _ en _ tn (fun eq => tb (eq ▸ eb))) _
    (mem_inter.mpr ⟨xe,xt⟩) _ (mem_inter.mpr ⟨we,m⟩))
  refine ⟨t,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ta,disjoint_left.mpr ?_⟩,tb⟩,xt⟩
  intro y yt ym
  simp only [mem_insert,mem_singleton] at ym
  rcases ym with rfl|rfl
  · have eq := card_le_one.mp (a.arm_deg (show 0 ∈ rim by decide)).le _
      (mem_filter.mpr ⟨ta,yt⟩) _ (mem_filter.mpr ⟨hf,by simp⟩)
    exact wt (eq.symm ▸ (show w ∈ ({g 0,w,u} : Finset α) by simp))
  have eq := card_le_one.mp (a.arm_deg (show 3 ∈ rim by decide)).le _
    (mem_filter.mpr ⟨ta,yt⟩) _ (mem_filter.mpr ⟨hl,by simp⟩)
  exact wt (eq.symm ▸ (show w ∈ ({g 3,w,v} : Finset α) by simp))

theorem pair_drop (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (vb : Valid M M b) (touch : ¬ b.1 ⊆ D)
    (kb : b.1 ⊆ K) (s : score K b.1 b.2 = 2) :
    2 ≤ (D \ K).card ∧ 2 ≤ (positions (D \ K) b.2).card := by
  obtain ⟨low,_,_,leaf,_,wv⟩ := pair_load a hw
  obtain ⟨bv,bq,-⟩ := both a hw vb touch
  obtain ⟨x,xi,y,yi,xy,⟨r,rb,xr,yr⟩,p,q⟩ := two_sides (w := w) vb bv
    (fun _ hi => (E757.deg_mono vb.1 _).trans (low _ hi)) bq (mem_insert_self _ _)
    ((E757.deg_mono vb.1 _).trans leaf) (mem_insert_self _ _) (by simp) (by simp)
    (fun eq => hw (eq.symm ▸ a.label.vertex (by decide : 3 ∈ verts five))) wv
  obtain ⟨ox,e,he,xe⟩ := missing_edge a hw hf hl vb touch p
  obtain ⟨_,j,hj,yj⟩ := missing_edge a hw hf hl vb touch q
  have notin : ∀ z ∈ b.2, ∀ t ∈ D \ b.1, z ∈ t → t ∈ D \ K := by
    intro z hz t ht zt
    obtain ⟨td,nb⟩ := mem_sdiff.mp ht
    have vk : Valid M K b := ⟨vb.1,kb,vb.2.2⟩
    exact mem_sdiff.mpr ⟨td,fun tk => nb ((vk.intact_iff s tk).mpr
      (not_disjoint_iff.mpr ⟨z,zt,hz⟩))⟩
  have ek := notin x xi e he xe
  have jk := notin y yi j hj yj
  have ne : e ≠ j := by
    intro eq
    have rn := (mem_sdiff.mp (mem_filter.mp (ox _ rb xr)).1).1
    have en := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp he).1).1).1
    have re : r ≠ e := fun h => (mem_sdiff.mp he).2 (h ▸ rb)
    exact xy (card_le_one.mp (a.lin.linear _ rn _ en re)
      _ (mem_inter.mpr ⟨xr,xe⟩) _ (mem_inter.mpr ⟨yr,eq.symm ▸ yj⟩))
  have sub : ({e,j} : System α) ⊆ D \ K := insert_subset ek (singleton_subset_iff.mpr jk)
  have ps : ({(⟨e,x⟩ : Position α),⟨j,y⟩} : Finset (Position α)) ⊆ positions (D \ K) b.2 :=
    insert_subset (mem_sigma.mpr ⟨ek,mem_inter.mpr ⟨xe,xi⟩⟩) (singleton_subset_iff.mpr
      (mem_sigma.mpr ⟨jk,mem_inter.mpr ⟨yj,yi⟩⟩))
  exact ⟨(card_pair ne).ge.trans (card_le_card sub),
    (card_pair (show (⟨e,x⟩ : Position α) ≠ ⟨j,y⟩ from fun eq => ne
      (congrArg Sigma.fst eq))).ge.trans (card_le_card ps)⟩

end JSP621.Score.Five
