module
public import JSP621.ColumnEdit

/-! Critical reductions for the terminal pair and triple tests of
§14. A cover of either edit hits the four-terminal set, so it has
at least one more point than a minimum cover of the upper system. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Obstruction FiveFrame Five
variable {α : Type*} [DecidableEq α] {N A H W K : System α} {g : ℕ → α}
  {i j : ℕ} {X E : Finset α} {x y r s w : α}

local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "U" => ends N A g

variable (d : CleanColumn N A g)
include d

theorem find_pair (bad : ¬ ∀ e ∈ B, (e ∩ U).card ≤ 1) :
    ∃ x y r s w : α, P 4 = {x,r} ∧ P 5 = {y,s} ∧ ({x,y,w} : Finset α) ∈ B := by
  push Not at bad
  obtain ⟨e,eb,lg⟩ := bad
  have en := (mem_filter.mp eb).1
  have only (i : ℕ) (hi : i ∈ rim) : (e ∩ P i).card ≤ 1 := by
    have arm := (mem_sdiff.mp (d.single (d.sing _ hi)).2.2).1
    have ne : e ≠ insert (g i) (P i) := fun eq => disjoint_left.mp (mem_filter.mp eb).2
      (eq.symm ▸ mem_insert_self _ _) (d.point hi).1
    exact (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _))).trans
      (d.lin.linear _ en _ arm ne)
  have low4 := only 4 (by decide)
  have low5 := only 5 (by decide)
  rw [ends,inter_union_distrib_left] at lg
  have := card_union_le (e ∩ P 4) (e ∩ P 5)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ P 4).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e ∩ P 5).card by omega)
  obtain ⟨xe,x4⟩ := mem_inter.mp hx
  obtain ⟨ye,y5⟩ := mem_inter.mp hy
  have xy : x ≠ y := fun eq =>
    disjoint_left.mp (d.apart 4 (by decide) 5 (by decide) (by decide)) x4 (eq.symm ▸ y5)
  have rest (i : ℕ) (hi : i ∈ rim) (z : α) (hz : z ∈ P i) : ∃ r, P i = {z,r} := by
    obtain ⟨r,er⟩ := card_eq_one.mp (show ((P i).erase z).card = 1 by
      rw [card_erase_of_mem hz,(d.single (d.sing _ hi)).1])
    exact ⟨r,by rw [←er,insert_erase hz]⟩
  obtain ⟨r,p4⟩ := rest _ (by decide) _ x4
  obtain ⟨s,p5⟩ := rest _ (by decide) _ y5
  obtain ⟨w,_,_,rfl⟩ := exists_third d.lin en xe ye xy
  exact ⟨x,y,r,s,w,p4,p5,eb⟩

theorem no_top : V ∉ T := fun h =>
  model_top d.toFiveFrame (mem_insert_of_mem (mem_filter.mp h).1)

private theorem reduce_plus (h : FiveHost H N A) (eq : tau G + 3 = tau N)
    (sub : X ⊆ U) (ne : X.Nonempty) (keep : E ∈ G → X ⊆ E) :
    ∃ K ⊆ insert X ((G).erase E), Critical K ∧ X ∈ K ∧ X ∉ G ∧
      6 * value unitCost K ≥ 18 + 12 * ((((T).erase E) \ K).card : ℤ) +
        12 * (if V ∈ K then 0 else 1) + 12 * (if E ∈ T then 1 else 0) := by
  let M := insert X ((G).erase E)
  have gn : ∀ e ∈ G, e.Nonempty := fun _ he =>
    card_pos.mp (by rw [(d.linear h).card3 _ he];decide)
  have mn : ∀ e ∈ M, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ne
    exact gn _ (mem_of_mem_erase he)
  obtain ⟨K,ks,tk,ck⟩ := reduce_critical mn
  obtain ⟨R,tr,_⟩ := exists_tauSet mn
  obtain ⟨z,hz⟩ := tr.1 _ (mem_insert_self _ _)
  obtain ⟨zx,zr⟩ := mem_inter.mp hz
  have cov : IsTransversal G R := by
    intro e he
    by_cases same : e = E
    · subst e
      exact ⟨z,mem_inter.mpr ⟨keep he zx,zr⟩⟩
    exact tr.1 _ (mem_insert_of_mem (mem_erase.mpr ⟨same,he⟩))
  have gt : tau G < tau K := by
    have := d.tau_hit cov ⟨z,mem_inter.mpr ⟨sub zx,zr⟩⟩
    have := tr.2
    omega
  have ns : ¬ K ⊆ G := fun s => gt.not_ge (tau_mono gn s)
  have xk : X ∈ K := by
    by_contra nk
    exact ns (fun e he => mem_of_mem_erase ((mem_insert.mp (ks he)).resolve_left
      (fun same => nk (same ▸ he))))
  have xg : X ∉ G := fun hit => ns (ks.trans (insert_subset hit (erase_subset _ _)))
  refine ⟨K,ks,ck,xk,xg,?_⟩
  have points : (verts K).card ≤ (verts G).card := by
    apply card_le_card
    intro z hz
    obtain ⟨e,he,ze⟩ := in_verts_iff.mp hz
    rcases mem_insert.mp (ks he) with rfl|em
    · rw [d.support_core h]
      exact mem_union_right _ (d.ends_sub (sub ze))
    exact mem_verts_of_mem (mem_of_mem_erase em) ze
  let L := (T).erase E
  have count : K.card + (L \ K).card + (if V ∈ K then 0 else 1) ≤ L.card + 2 := by
    have split := card_sdiff_add_card_inter L K
    have cases : ∀ e ∈ K, e = X ∨ e = V ∨ e ∈ L ∩ K := by
      intro e he
      rcases mem_insert.mp (ks he) with q|m
      · exact Or.inl q
      obtain ⟨ne,eg⟩ := mem_erase.mp m
      exact Or.inr ((mem_insert.mp eg).imp_right fun et => mem_inter.mpr ⟨mem_erase.mpr ⟨ne,et⟩,he⟩)
    split
    · have le := (card_le_card (show K ⊆ insert X (insert V (L ∩ K)) by
        intro e he
        simp only [mem_insert]
        exact cases e he)).trans (card_insert_le _ _)
      have := card_insert_le V (L ∩ K)
      omega
    next nv =>
      have le := (card_le_card (show K ⊆ insert X (L ∩ K) from fun e he =>
        mem_insert.mpr ((cases e he).imp_right fun m => m.resolve_left
          (fun q => nv (q ▸ he))))).trans (card_insert_le _ _)
      omega
  have gcard : (G).card = (T).card + 1 := card_insert_of_notMem d.no_top
  have diff : L.card + (if E ∈ T then 1 else 0) = (T).card := by
    split
    next hv => exact card_erase_add_one hv
    next hv => rw [show L = T from erase_eq_of_notMem hv,Nat.add_zero]
  have val := d.value_core h
  rw [ordinary_value] at val ⊢
  unfold L at count diff
  split_ifs at * <;> omega

theorem pair_edit (h : FiveHost H N A) (eq : tau G + 3 = tau N)
    (p4 : P 4 = {x,r}) (p5 : P 5 = {y,s}) (old : ({x,y,w} : Finset α) ∈ B) :
    ∃ K, ColumnEdit H N A g K {x,y} {x,y,w} 4 5 ∧ ColumnEdit H N A g K {x,y} {x,y,w} 5 4 ∧
      6 * (value unitCost K - 2) ≥ 18 + 12 * ((((T).erase {x,y,w}) \ K).card : ℤ) +
        12 * (if V ∈ K then 0 else 1) := by
  have sub : ({x,y} : Finset α) ⊆ U := by simp [ends,p4,p5,insert_subset_iff]
  have ne : ({x,y} : Finset α).Nonempty := insert_nonempty _ _
  have sz := card_pair (triple_ne d.lin (mem_filter.mp old).1).1
  have ins : ({x,y} : Finset α) ⊆ {x,y,w} := by simp [insert_subset_iff]
  obtain ⟨K,ks,cr,xk,xg,val⟩ := d.reduce_plus h eq sub ne (fun _ => ins)
  rw [ite_eq_left (d.exterior_sub old)] at val
  have adm : ∀ k ∈ ({0,3} : Finset ℕ), ClassQ (columnOrd K (D k) {x,y}) := by
    intro k hk
    rw [columnOrd,ite_eq_left sz]
    apply (d.ordinary h hk).sub
    intro e he
    obtain ⟨neq,he⟩ := mem_erase.mp he
    obtain ⟨no,ek⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨neq,mem_of_mem_erase ((mem_insert.mp (ks ek)).resolve_left no)⟩
  have build (i j : ℕ) (ij : i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4)
      (hit : (({x,y} : Finset α) ∩ P j).Nonempty) :
      ColumnEdit H N A g K {x,y} {x,y,w} i j :=
    ⟨d,h,ij,sub,xg,Or.inr ⟨old,ins,sz⟩,fun bad => by omega,fun _ => hit,
      iff_of_true xk ne.ne_empty,ks,cr,adm⟩
  exact ⟨K,build 4 5 (by decide) ⟨y,by simp [p5]⟩,build 5 4 (by decide) ⟨x,by simp [p4]⟩,
    by omega⟩

theorem triple_edit (h : FiveHost H N A) (eq : tau G + 3 = tau N)
    (sub : X ⊆ U) (sz : X.card = 3)
    (cl : ∀ i ∈ ({0,3} : Finset ℕ), ClassQ (insert X ((G).erase (D i)))) :
    ∃ K i j, ColumnEdit H N A g K X ∅ i j ∧
      6 * value unitCost K ≥ 18 + 12 * (((T) \ K).card : ℤ) +
        12 * (if V ∈ K then 0 else 1) := by
  have ne : X.Nonempty := card_pos.mp (by omega)
  have notin : ∅ ∉ G := fun he => by
    have := (d.linear h).card3 _ he
    rw [card_empty] at this
    omega
  have absent : ∅ ∉ T := fun he => notin (mem_insert_of_mem he)
  obtain ⟨K,ks,cr,xk,xg,val⟩ := d.reduce_plus h eq sub ne (fun he => (notin he).elim)
  rw [erase_eq_of_notMem absent,ite_eq_right absent,mul_zero,add_zero] at val
  have full : P 4 ⊆ X ∨ P 5 ⊆ X := by
    by_contra! no
    have sm (k : ℕ) (hk : k ∈ rim) (ns : ¬ P k ⊆ X) : (X ∩ P k).card ≤ 1 := by
      have lt := card_lt_card (show X ∩ P k ⊂ P k from ⟨inter_subset_right,
        fun s => ns (s.trans inter_subset_left)⟩)
      rw [(d.single (d.sing k hk)).1] at lt
      omega
    have a := sm 4 (by decide) no.1
    have b := sm 5 (by decide) no.2
    have le := card_union_le (X ∩ P 4) (X ∩ P 5)
    rw [←inter_union_distrib_left,inter_eq_left.mpr (show X ⊆ P 4 ∪ P 5 from sub)] at le
    omega
  obtain ⟨i,j,ij,keep⟩ : ∃ i j, (i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4) ∧ P j ⊆ X := by
    rcases full with a|b
    · exact ⟨5,4,by decide,a⟩
    exact ⟨4,5,by decide,b⟩
  refine ⟨K,i,j,⟨d,h,ij,sub,xg,Or.inl rfl,fun _ => keep,fun bad => by omega,
    iff_of_true xk ne.ne_empty,ks,cr,?_⟩,val⟩
  intro k hk
  rw [columnOrd,ite_eq_right (by omega)]
  apply (cl k hk).sub
  intro e he
  obtain ⟨neq,ek⟩ := mem_erase.mp he
  exact mem_insert.mpr ((mem_insert.mp (ks ek)).imp_right (fun eh =>
    mem_erase.mpr ⟨neq,mem_of_mem_erase eh⟩))

end JSP621.Score.CleanColumn
