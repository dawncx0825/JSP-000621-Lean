module
public import JSP621.SharedProtect

/-! Delete p₁, working in the coordinates of the first copy. All
surviving spokes lie in the special component. Each of the other two
columns supplies a protected position, at its foot or at the centre. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ} {Q : Finset (Occ α)}
local notation "N" => (insert T G)
local notation "U" => ({g 6,g 0,g 1} : Finset α)
local notation "V" => ({g 6,g 2,g 3} : Finset α)
local notation "W" => ({g 6,g 4,g 5} : Finset α)
local notation "R" => ({g 1,g 3,g 5} : Finset α)

variable (d : SharedRow H G A D T g)
include d

theorem spokes : U ∈ A ∧ V ∈ A ∧ W ∈ A ∧ R ∈ A := by
  have f : ∀ i j k : ℕ, ({i,j,k} : Finset ℕ) ∈ five →
      ({g i,g j,g k} : Finset α) ∈ A := fun _ _ _ h => by
    simpa only [image_insert,image_singleton] using d.label.edge h
  exact ⟨f _ _ _ (by decide),f _ _ _ (by decide),f _ _ _ (by decide),f _ _ _ (by decide)⟩

theorem dif {i j : ℕ} (hi : i ∈ seven) (hj : j ∈ seven) (ne : i ≠ j) :
    g i ≠ g j := fun eq => ne (d.inj hi hj eq)

theorem spoke_ne : U ≠ V ∧ U ≠ W ∧ V ≠ W ∧ U ≠ R ∧ V ≠ R ∧ W ≠ R := by
  have nr : g 6 ∉ R := by
    simp [d.dif (by decide : 6 ∈ seven) (by decide : 1 ∈ seven) (by decide),
      d.dif (by decide : 6 ∈ seven) (by decide : 3 ∈ seven) (by decide),
      d.dif (by decide : 6 ∈ seven) (by decide : 5 ∈ seven) (by decide)]
  have ut : g 0 ∈ U := by simp
  have vt : g 2 ∈ V := by simp
  have nv : g 0 ∉ V := by
    simp [d.dif (by decide : 0 ∈ seven) (by decide : 6 ∈ seven) (by decide),
      d.dif (by decide : 0 ∈ seven) (by decide : 2 ∈ seven) (by decide),
      d.dif (by decide : 0 ∈ seven) (by decide : 3 ∈ seven) (by decide)]
  have nw : g 0 ∉ W := by
    simp [d.dif (by decide : 0 ∈ seven) (by decide : 6 ∈ seven) (by decide),
      d.dif (by decide : 0 ∈ seven) (by decide : 4 ∈ seven) (by decide),
      d.dif (by decide : 0 ∈ seven) (by decide : 5 ∈ seven) (by decide)]
  have nw' : g 2 ∉ W := by
    simp [d.dif (by decide : 2 ∈ seven) (by decide : 6 ∈ seven) (by decide),
      d.dif (by decide : 2 ∈ seven) (by decide : 4 ∈ seven) (by decide),
      d.dif (by decide : 2 ∈ seven) (by decide : 5 ∈ seven) (by decide)]
  exact ⟨fun e => nv (e ▸ ut),fun e => nw (e ▸ ut),fun e => nw' (e ▸ vt),
    fun e => nr (e ▸ mem_insert_self _ _),fun e => nr (e ▸ mem_insert_self _ _),
    fun e => nr (e ▸ mem_insert_self _ _)⟩

theorem spoke_row : g 1 ∉ T := by
  rw [d.row]
  simp [d.dif (by decide : 1 ∈ seven) (by decide : 0 ∈ seven) (by decide),
    d.dif (by decide : 1 ∈ seven) (by decide : 2 ∈ seven) (by decide),
    d.dif (by decide : 1 ∈ seven) (by decide : 4 ∈ seven) (by decide)]

variable (hub : deg (insert T G) (g 6) = 3) (k : SharedCost (insert T G) K S T (g 1) c)
include k

theorem missed : U ∉ K ∧ R ∉ K := by
  have out : ∀ e ∈ K, g 1 ∉ e := fun e he =>
    disjoint_singleton_right.mp (mem_filter.mp (k.sub he)).2
  exact ⟨fun he => out _ he (by simp),fun he => out _ he (by simp)⟩

theorem first_outside (q : Family (S.erase T) S Q) (a : Occ α) (ha : a ∈ Q) :
    g 0 ∉ a.2 := by
  intro h
  have v := q.1 _ ha
  have vb : Valid (S.erase T) a.1 a := ⟨v.1,Subset.refl _,v.2.2⟩
  have low := vb.degree h
  have sk := (isClosedIn_of_mem_comps k.special).1
  have below := v.2.1.trans sk
  have ts : T ∉ a.1 := fun ht => (mem_erase.mp (v.1 ht)).1 rfl
  have us : U ∉ a.1 := fun hu => (d.missed k).1 (below hu)
  have diff : U ≠ T := fun eq => d.spoke_row (eq ▸ (by simp : g 1 ∈ U))
  have rem : insert T (insert U (a.1.filter (g 0 ∈ ·))) ⊆ (N).filter (g 0 ∈ ·) := by
    exact insert_subset (mem_filter.mpr ⟨d.sub d.ta,d.on (by decide)⟩)
      (insert_subset (mem_filter.mpr ⟨d.sub d.spokes.1,by simp⟩) (filter_subset_filter _
        ((below.trans k.sub).trans (del_subset _ _))))
  have bound := card_le_card rem
  rw [card_insert_of_notMem (by simp [diff.symm,ts]),card_insert_of_notMem (by simp [us])] at bound
  have n := (d.degrees _ (d.on (by decide : 0 ∈ ({0,2,4} : Finset ℕ)))).2.2
  unfold deg at low n
  omega

include hub
theorem spoke_center : g 6 ∈ verts S ∧ ∀ e ∈ S, g 6 ∈ e → e = V ∨ e = W := by
  have h6 : g 6 ∈ verts K := by
    rw [k.support]
    exact mem_erase.mpr ⟨d.dif (by decide) (by decide) (by decide),verts_mono d.sub d.hub.1⟩
  obtain ⟨u,v,w,_⟩ := d.spokes
  obtain ⟨uv,uw,vw,_⟩ := d.spoke_ne
  have eq : ({U,V,W} : System α) = (N).filter (g 6 ∈ ·) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨d.sub u,by simp⟩)
        (insert_subset (mem_filter.mpr ⟨d.sub v,by simp⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨d.sub w,by simp⟩)))
    · change deg N (g 6) ≤ _
      rw [hub,card_insert_of_notMem (by simp only [mem_insert,mem_singleton,uv,uw,or_self,not_false_eq_true]),card_pair vw]
  have other : ∀ e ∈ K, g 6 ∈ e → e = V ∨ e = W := by
    intro e he x
    have em : e ∈ ({U,V,W} : System α) := eq.symm ▸
      mem_filter.mpr ⟨del_subset _ _ (k.sub he),x⟩
    simpa only [mem_insert,mem_singleton] using
      (mem_insert.mp em).resolve_left (fun q => (d.missed k).1 (q ▸ he))
  refine ⟨?_,fun e he => other e ((isClosedIn_of_mem_comps k.special).1 he)⟩
  obtain ⟨e,he,h6e⟩ := in_verts_iff.mp h6
  apply mem_verts_of_mem ((isClosedIn_of_mem_comps k.special).2 e he _) h6e
  rcases other e he h6e with rfl|rfl
  · exact not_disjoint_iff.mpr ⟨g 2,by simp,mem_verts_of_mem k.ts (d.on (by decide))⟩
  exact not_disjoint_iff.mpr ⟨g 4,by simp,mem_verts_of_mem k.ts (d.on (by decide))⟩

theorem no_copy : ¬ Copy S := by
  intro cp
  have sk := (isClosedIn_of_mem_comps k.special).1
  have sn := (sk.trans k.sub).trans (del_subset _ _)
  have diff : A ≠ S := fun eq => (d.missed k).1 (sk (eq ▸ d.spokes.1))
  have eq := (d.cp.overlap cp d.tr d.first d.rob d.sub sn diff).2.1
  exact d.hub.2 (eq ▸ mem_inter.mpr ⟨d.hub.1,(d.spoke_center hub k).1⟩)


omit d hub k in
private theorem four_pos {a b x y : Position α} (ab : a.2 ≠ b.2)
    (ax : a.1 ≠ x.1) (ay : a.1 ≠ y.1) (bx : b.1 ≠ x.1) (by' : b.1 ≠ y.1)
    (xy : x.1 ≠ y.1 ∨ x.2 ≠ y.2) : ({a,b,x,y} : Finset _).card = 4 := by
  have nab : a ≠ b := fun e => ab (e ▸ rfl)
  have nax : a ≠ x := fun e => ax (e ▸ rfl)
  have nay : a ≠ y := fun e => ay (e ▸ rfl)
  have nbx : b ≠ x := fun e => bx (e ▸ rfl)
  have nby : b ≠ y := fun e => by' (e ▸ rfl)
  have nxy : x ≠ y := fun e => xy.elim (fun z => z (e ▸ rfl)) (fun z => z (e ▸ rfl))
  simp [nab,nax,nay,nbx,nby,nxy]

set_option maxHeartbeats 700000 in
theorem shield (q : Family (S.erase T) S Q) :
    ∃ F ⊆ incidences N S, F.card = 4 ∧
      (∀ p ∈ F, ∀ a ∈ Q, score S a.1 a.2 = 2 → p.2 ∉ a.2) ∧
      (∃ p ∈ F, ∀ a ∈ Q, p.2 ∉ a.2) := by
  obtain ⟨hs,all⟩ := d.spoke_center hub k
  obtain ⟨uv,uw,vw,ur,vr,wr⟩ := d.spoke_ne
  obtain ⟨u,v,w,r⟩ := d.spokes
  let a : Position α := ⟨U,g 0⟩
  let b : Position α := ⟨U,g 6⟩
  let x : Position α := if V ∈ S then ⟨R,g 3⟩ else ⟨V,g 6⟩
  let y : Position α := if W ∈ S then ⟨R,g 5⟩ else ⟨W,g 6⟩
  let Good := fun p : Position α => p ∈ incidences N S ∧
     ∀ j ∈ Q, score S j.1 j.2 = 2 → p.2 ∉ j.2
  have sk := (isClosedIn_of_mem_comps k.special).1
  have sn := (sk.trans k.sub).trans (del_subset _ _)
  have un : U ∈ N \ S := mem_sdiff.mpr ⟨d.sub u,fun r => (d.missed k).1 (sk r)⟩
  have rn : R ∈ N \ S := mem_sdiff.mpr ⟨d.sub r,fun r => (d.missed k).2 (sk r)⟩
  have first := d.first_outside k q
  have ga : Good a := ⟨mem_sigma.mpr ⟨un,mem_inter.mpr
    ⟨by simp [a],mem_verts_of_mem k.ts (d.on (by decide))⟩⟩,fun _ h _ => first _ h⟩
  have miss : ∀ j ∈ Q, score S j.1 j.2 = 2 → Disjoint T j.2 := by
    intro j hj tj
    by_contra bad
    have h := q.1 j hj
    exact (mem_erase.mp (h.1 ((h.intact_iff tj k.ts).mpr bad))).1 rfl
  have center : ∀ j ∈ Q, score S j.1 j.2 = 2 → g 6 ∉ j.2 := by
    intro j hj tj h6
    obtain ⟨e,he,xe,sub⟩ := (q.1 _ hj).inner_edge h6
    rcases all _ ((q.1 _ hj).2.1 he) xe with rfl|rfl
    · exact disjoint_left.mp (miss j hj tj) (d.on (by decide : 2 ∈ ({0,2,4} : Finset ℕ)))
        (sub (by simp))
    exact disjoint_left.mp (miss j hj tj) (d.on (by decide : 4 ∈ ({0,2,4} : Finset ℕ)))
      (sub (by simp))
  have gb : Good b := ⟨mem_sigma.mpr ⟨un,mem_inter.mpr ⟨by simp [b],hs⟩⟩,center⟩
  have foot : ∀ {e : Finset α} {i j : ℕ}, e ∈ S → g i ∈ T → g i ∈ e →
      g i ≠ g 6 → g 6 ∈ e → g j ∈ e → g j ∈ R → Good ⟨R,g j⟩ := by
    intro e i j he it ie ne h6 je jr
    refine ⟨mem_sigma.mpr ⟨rn,mem_inter.mpr ⟨jr,mem_verts_of_mem he je⟩⟩,?_⟩
    intro l hl sl jx
    have val := q.1 _ hl
    have base := (val.intact_iff sl he).mpr (not_disjoint_iff.mpr ⟨g j,je,jx⟩)
    exact ne (val.one_outside (fun _ h => (d.tr.linear.card3 _ (sn h)).le) base
      ie (disjoint_left.mp (miss l hl sl) it) h6 (center l hl sl))
  have gx : Good x := by
    unfold x
    split
    next h =>
      exact foot h (d.on (by decide : 2 ∈ ({0,2,4} : Finset ℕ))) (by simp)
        (d.dif (by decide) (by decide) (by decide)) (by simp) (by simp) (by simp)
    next h => exact ⟨mem_sigma.mpr ⟨mem_sdiff.mpr ⟨d.sub v,h⟩,mem_inter.mpr ⟨by simp,hs⟩⟩,center⟩
  have gy : Good y := by
    unfold y
    split
    next h =>
      exact foot h (d.on (by decide : 4 ∈ ({0,2,4} : Finset ℕ))) (by simp)
        (d.dif (by decide) (by decide) (by decide)) (by simp) (by simp) (by simp)
    next h => exact ⟨mem_sigma.mpr ⟨mem_sdiff.mpr ⟨d.sub w,h⟩,mem_inter.mpr ⟨by simp,hs⟩⟩,center⟩
  have c1 : U ≠ x.1 := by unfold x;split;exact ur;exact uv
  have c2 : U ≠ y.1 := by unfold y;split;exact ur;exact uw
  have xy : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    unfold x y
    split <;> split
    · exact Or.inr (show g 3 ≠ g 5 from d.dif (by decide) (by decide) (by decide))
    · exact Or.inl wr.symm
    · exact Or.inl vr
    exact Or.inl vw
  have good : ∀ p ∈ ({a,b,x,y} : Finset _), Good p := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  exact ⟨_,fun _ h => (good _ h).1,four_pos (a := a) (b := b) (x := x) (y := y) (show g 0 ≠ g 6 from
    d.dif (by decide) (by decide) (by decide)) c1 c2 c1 c2 xy,fun _ h => (good _ h).2,
    a,by simp,first⟩

end JSP621.Score.SharedRow
