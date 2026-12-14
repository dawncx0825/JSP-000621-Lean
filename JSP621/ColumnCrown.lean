module
public import JSP621.ColumnBill
public import JSP621.MarkLabel

/-! Expand the surviving marked arm at the identified point. A block
that uses the upper row internally there cannot ignore both fresh
edges. An intact block meeting a fresh edge traps all old points. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Packing Score Block
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {G : System α} {V Y : Finset α}
  {a : Occ α} {x : α}
local notation "L" => swap g G
local notation "K" => old g G

theorem column_old (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (nt : T g ∉ G) (sub : a.1 ⊆ G) : score L a.1 a.2 ≤ score K a.1 a.2 := by
  have le := restore_degree (disjoint_singleton_left.mpr nt) (apart hd) (grid_degree hg) sub
  rw [singleton_union] at le
  exact le

theorem column_touch (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (cl : ClassQ L) (zv : g 3 ∈ V) (low : ∀ x ∈ V, x ≠ g 3 → deg G x ≤ 2)
    (va : Valid L L a) (pos : 0 < score L a.1 a.2) (bad : ¬ a.1 ⊆ G.erase V) :
    ¬ a.1 ⊆ G ∧ g 3 ∈ a.2 := by
  have support : ¬ a.1 ⊆ G := by
    intro sub
    have vb : V ∈ a.1 := by
      by_contra no
      exact bad fun _ he => mem_erase.mpr ⟨fun eq => no (eq ▸ he),sub he⟩
    have inside : g 3 ∈ a.2 := by
      by_contra out
      have lim : ∀ x ∈ V, deg a.1 x ≤ 2 := by
        intro x xv
        by_cases eq : x = g 3
        · subst x
          exact (va.end_one (mem_sdiff.mpr ⟨mem_verts_of_mem vb zv,out⟩)).trans (by decide)
        exact (E757.deg_mono sub _).trans (low _ xv eq)
      exact out (Five.low_row va vb lim _ zv).1
    have more : 2 ≤ (positions (L \ a.1) a.2).card := by
      let F : Finset α := {g 0,g 3,g 4}
      let J : Finset α := {g 1,g 3,g 5}
      have pf : (⟨F,g 3⟩ : Σ _ : Finset α, α) ∈ positions (L \ a.1) a.2 := by
        have h : F ∈ R g := by simp [F,layout]
        exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ h,fun k =>
          disjoint_left.mp (apart hd) h (sub k)⟩,mem_inter.mpr ⟨by simp [F],inside⟩⟩
      have pj : (⟨J,g 3⟩ : Σ _ : Finset α, α) ∈ positions (L \ a.1) a.2 := by
        have h : J ∈ R g := by simp [J,layout]
        exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ h,fun k =>
          disjoint_left.mp (apart hd) h (sub k)⟩,mem_inter.mpr ⟨by simp [J],inside⟩⟩
      by_contra! lo
      have eq := congrArg Sigma.fst (card_le_one.mp (show (positions (L \ a.1) a.2).card ≤ 1
        by omega) _ pf _ pj)
      change F = J at eq
      have bad := (eq ▸ (mem_insert_self (g 0) {g 3,g 4}) : g 0 ∈ J)
      simp [J,hg.eq_iff] at bad
    unfold score at pos
    omega
  exact ⟨support,touched hg hd (fun _ h => (cl.1.1.card3 _ h).le) va support⟩

private theorem full_sum (va : Valid L L a) :
    ∑ x ∈ a.2, deg a.1 x = 16 := by
  obtain ⟨_,_,k,p,hp,hb,hi⟩ := va
  have d : Label (base k) a.1 p := ⟨hp.mono (by rw [show verts (base k) = ends ∪ interior
    from (incidence k).2.1]),hb.symm⟩
  have all : ∀ j : Fin 3, ∑ i ∈ interior, deg (base j) i = 16 := by decide +kernel
  rw [hi,inside,sum_image (hp.mono (coe_subset.mpr subset_union_right)),←all k]
  apply sum_congr rfl
  intro i hi
  exact (d.degree (by rw [show verts (base k) = ends ∪ interior from (incidence k).2.1]
                      exact mem_union_right _ hi)).symm

theorem load (hg : Function.Injective g) (nt : T g ∉ G)
    (hd : Disjoint (row g) (verts G)) (x : α) :
    deg K x + (if x = g 3 then 1 else 0) ≤ deg L x := by
  have dr : (L) \ G = R g := by
    ext e
    simp only [swap,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp (apart hd) h⟩⟩
  have dt : (K) \ G = {T g} := by ext;simp [old,nt]
  have dl := split_degree (show G ⊆ L from subset_union_right) x
  have dk := split_degree (show G ⊆ K from subset_insert _ _) x
  rw [dr] at dl
  rw [dt] at dk
  rw [dk,dl,add_assoc]
  apply Nat.add_le_add_left
  split
  · rename_i eq
    subst x
    have two : 2 ≤ deg (R g) (g 3) := by
      have sz : (R g).card = 3 := cardR hg
      have sub : R g ⊆ insert {g 2,g 0,g 1} ((R g).filter (g 3 ∈ ·)) := by
        intro e he
        have h := he
        rw [layout,mem_insert,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact mem_insert_self _ _
        all_goals exact mem_insert_of_mem (mem_filter.mpr ⟨he,by simp⟩)
      have := (card_le_card sub).trans (card_insert_le _ _)
      unfold deg;omega
    have one : deg ({T g} : System α) (g 3) ≤ 1 :=
      (card_le_card (filter_subset _ _)).trans (card_singleton _).le
    omega
  exact grid_degree hg x

theorem column_full (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (nt : T g ∉ G) (cl : ClassQ L) (co : Connected L) (va : Valid L L a)
    (full : score L a.1 a.2 = 2) (hit : ¬ a.1 ⊆ G) (high : 2 ≤ deg K (g 3))
    (ys : Y ⊆ verts K) (ny : Y.card = 4) (zy : g 3 ∉ Y) :
    ∑ x ∈ Y, deg K x ≤ 9 := by
  have hc : ∀ e ∈ L, e.card ≤ 3 := fun _ he => (cl.1.1.card3 _ he).le
  obtain ⟨_,oldsub,_⟩ := trapped hg hd hc va hit full co (Subset.refl G)
  obtain ⟨ends,fill⟩ := intact hg hd hc va hit full
  have yin : verts K ⊆ a.2 := by
    rw [old,verts_insert]
    refine union_subset (by simpa only [T,image_insert,image_singleton] using fill) ?_
    intro x hx
    by_contra out
    have hm := mem_sdiff.mpr ⟨verts_mono oldsub hx,out⟩
    rw [ends] at hm
    exact disjoint_right.mp hd hx (by simp [row] at hm ⊢;tauto)
  have keep : ∀ x ∈ a.2, deg L x ≤ deg a.1 x := by
    intro x hx
    apply card_le_card
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(va.intact_iff full he).mpr (not_disjoint_iff.mpr ⟨x,xe,hx⟩),xe⟩
  have zi : g 3 ∈ a.2 := touched hg hd hc va hit
  have z3 := (load hg nt hd (g 3)).trans (keep _ zi)
  rw [ite_eq_left rfl] at z3
  have ii := insert_subset zi (ys.trans yin)
  have few : ∑ x ∈ Y, deg K x ≤ ∑ x ∈ Y, deg a.1 x := by
    refine sum_le_sum (fun x hx => ?_)
    have := (load hg nt hd x).trans (keep _ (yin (ys hx)))
    omega
  have low : ∑ _ ∈ a.2 \ insert (g 3) Y, 2 ≤ ∑ x ∈ a.2 \ insert (g 3) Y, deg a.1 x :=
    sum_le_sum (fun _ h => (show Valid a.1 a.1 a from ⟨Subset.refl _,Subset.refl _,va.2.2⟩).degree
      (mem_sdiff.mp h).1)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ii,va.seven,card_insert_of_notMem zy,ny] at low
  have sum := sum_sdiff (f := deg a.1) ii
  rw [sum_insert zy,full_sum va] at sum
  omega

end JSP621.Crown
