module
public import JSP621.ColumnCharge

/-! Verification of the hypotheses on a distinguished component. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
variable (m : ColumnEdit H N A g K X E i j)
include m

theorem mark_size (hk : k ∈ ({0,3} : Finset ℕ)) : (D k).card = 3 :=
  (m.col.linear m.host).card3 _ (mem_insert_of_mem (m.col.marked_mem m.host hk))

theorem mark_ne : D 0 ≠ D 3 := by
  intro eq
  have a := m.col.toFiveFrame
  have pre := m.col.sing
  have sub : P 0 ⊆ P 3 := by
    intro x hx
    have hm : x ∈ D 3 := eq ▸ mem_insert_of_mem hx
    exact (mem_insert.mp hm).resolve_left (fun e => disjoint_left.mp
      (a.single (pre 0 (by decide))).2.1 hx (e.symm ▸ (a.point (by decide)).1))
  exact a.distinct (pre 0 (by decide)) (pre 3 (by decide)) (by decide)
    (eq_of_subset_of_card_le sub (by rw [(a.single (pre 0 (by decide))).1,
      (a.single (pre 3 (by decide))).1]))

theorem saving (hc : C ∈ comps K) (h₀ : D 0 ∈ C) (h₃ : D 3 ∈ C) :
    ∃ Y ⊆ verts C, Y.card = 4 ∧ g 0 ∉ Y ∧ 2 ≤ deg C (g 0) ∧
      ∀ x ∈ Y, 3 ≤ deg C x + fee x := by
  have a := m.col.toFiveFrame
  have p := m.col.sing
  have va : P 0 ∪ P 3 ⊆ verts C := union_subset
    (fun _ hx => mem_verts_of_mem h₀ (mem_insert_of_mem hx))
    (fun _ hx => mem_verts_of_mem h₃ (mem_insert_of_mem hx))
  have far : Disjoint (P 0 ∪ P 3) (verts A) := disjoint_union_left.mpr
    ⟨(a.single (p 0 (by decide))).2.1,(a.single (p 3 (by decide))).2.1⟩
  refine ⟨_,va,?_,fun h => disjoint_left.mp far h (a.point (by decide)).1,?_,?_⟩
  · rw [card_union_of_disjoint (m.host.apart a m.col.single_eq),
      (a.single (p 0 (by decide))).1,(a.single (p 3 (by decide))).1]
  · have sub : ({D 0,D 3} : System α) ⊆ C.filter (g 0 ∈ ·) :=
      insert_subset (mem_filter.mpr ⟨h₀,mem_insert_self _ _⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨h₃,mem_insert_self _ _⟩))
    exact (card_pair m.mark_ne).ge.trans (card_le_card sub)
  intro x hx
  have xa := disjoint_left.mp far hx
  have xi : x ∉ P i := by
    have ii : i ∈ ({4,5} : Finset ℕ) := by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have alt : i ≠ 0 ∧ i ≠ 3 := by rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact disjoint_left.mp (disjoint_union_left.mpr
      ⟨(m.col.apart i ii 0 (by decide) alt.1).symm,
        (m.col.apart i ii 3 (by decide) alt.2).symm⟩) hx
  have le : deg N x ≤ deg J x := by
    apply card_le_card
    intro f hf
    obtain ⟨fn,xf⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨fn,disjoint_singleton_right.mpr ?_⟩,xf⟩
    intro hit
    have sa : f ∈ N \ A := mem_sdiff.mpr ⟨fn,fun h => xa (mem_verts_of_mem h xf)⟩
    have same := (a.arm m.ir).unique ⟨sa,hit⟩
      ⟨(a.single (p i m.ir)).2.2,mem_insert_self _ _⟩
    rw [same] at xf
    exact xi ((mem_insert.mp xf).resolve_left fun eq => xa (eq.symm ▸ (a.point m.ir).1))
  have hi : ∀ k ∈ rim, x ∈ P k → 3 ≤ deg N x := by
    intro k hk h
    exact a.outside_high (mem_sdiff.mp (a.single (p k hk)).2.2).1
      ⟨g k,mem_inter.mpr ⟨mem_insert_self _ _,(a.point hk).1⟩⟩ (mem_insert_of_mem h) xa
  have three := (mem_union.mp hx).elim (hi 0 (by decide)) (hi 3 (by decide))
  exact three.trans (le.trans (m.charge_deg hc (va hx) xa))

theorem bill (hc : C ∈ comps K) (special : ¬ (Disjoint (verts C) V ∧ X ∉ C))
    (hk : k ∈ ({0,3} : Finset ℕ)) (both : D k ∈ C → D 0 ∈ C ∧ D 3 ∈ C) :
    ColumnBill H C (g 0) (D k) V X fee := by
  have a := m.col.toFiveFrame
  have cs := (isClosedIn_of_mem_comps hc).1
  have vs := (verts_mono cs).trans m.support
  have old : ∀ e ∈ C, e ≠ X → e ∈ G := fun _ he ne => (m.old (cs he) ne).1
  have low : ∀ x ∈ V, x ≠ g 0 → deg (C.erase V) x ≤ 1 := by
    intro x hx ne
    apply le_trans _ (model_low a (m.col.top_sub hx) ne)
    apply card_le_card
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨nv,ec⟩ := mem_erase.mp he
    have nx : e ≠ X := fun eq => disjoint_left.mp m.away (m.col.top_sub hx) (eq ▸ xe)
    exact mem_filter.mpr ⟨(del_subset _ _) ((mem_insert.mp (old _ ec nx)).resolve_left nv),xe⟩
  have zx := disjoint_left.mp m.away (a.point (by decide : 0 ∈ rim)).1
  have vx := m.away.mono_left m.col.top_sub
  refine ⟨m.host.first,m.cr.component (fun _ => m.no_empty) hc,component_connected (fun _ => m.no_empty) hc,
    (m.adm k hk).sub ?_,?_,?_,?_,m.mark_size hk,mem_insert_self _ _,mem_insert_self _ _,
    zx,?_,vx,?_,?_,?_,?_⟩
  · unfold columnOrd
    split
    · exact erase_subset_erase _ (erase_subset_erase _ cs)
    exact erase_subset_erase _ cs
  · intro e he ne
    by_cases ex : e = X
    · subst e
      have dis := m.col.away ((show ({0,3} : Finset ℕ) ⊆ {0,1,2,3} by decide) hk)
      have sep := disjoint_insert_right.mpr ⟨zx,dis.mono_left m.ext⟩
      rw [markedArm,disjoint_iff_inter_eq_empty.mp sep,card_empty];decide
    exact (m.col.linear m.host).linear _ (old _ he ex) _
      (mem_insert_of_mem (m.col.marked_mem m.host hk)) ne
  · have num := (card_le_card (cs.trans m.sub)).trans (card_insert_le _ _)
    have := card_le_card (erase_subset E G)
    have := card_le_card vs
    have := m.col.size_core m.host
    have := m.host.sz
    unfold size at *
    omega
  · refine ⟨verts A \ V,?_,?_⟩
    · have := card_sdiff_add_card_eq_card m.col.top_sub
      have := (m.col.diagram m.host).top_card
      have : (verts A).card = 7 := a.label.points.symm.trans (by decide)
      omega
    apply Disjoint.mono_right vs
    rw [m.col.support_core m.host]
    exact disjoint_union_right.mpr ⟨sdiff_disjoint,
      (exterior_disjoint N A).mono_left sdiff_subset⟩
  · intro x hx ne
    have s : C.filter (x ∈ ·) ⊆ insert V ((C.erase V).filter (x ∈ ·)) := by
      intro e he
      by_cases h : e = V
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨h,(mem_filter.mp he).1⟩,
        (mem_filter.mp he).2⟩)
    exact ((card_le_card s).trans (card_insert_le ..)).trans (Nat.succ_le_succ (low x hx ne))
  · intro no nx
    obtain ⟨x,xc,xv⟩ := not_disjoint_iff.mp (fun dis => special ⟨dis,nx⟩)
    have cap := low x xv (fun eq => no (eq ▸ xc))
    rw [erase_eq_of_notMem (show V ∉ C from fun h => no (mem_verts_of_mem h
      (mem_insert_self _ _)))] at cap
    exact ⟨x,le_antisymm cap (one_le_deg xc)⟩
  · exact fun h _ => m.saving hc (both h).1 (both h).2
  · intro _ two
    obtain ⟨y,hy⟩ := m.pair two
    obtain ⟨yx,yp⟩ := mem_inter.mp hy
    exact ⟨y,yx,by simp [charge,unpaid,two,yp]⟩
  intro b hb
  have base : b.1 ⊆ T := by
    intro e he
    obtain ⟨nx,h⟩ := mem_erase.mp (hb.1 he)
    obtain ⟨nv,h⟩ := mem_erase.mp h
    exact (mem_insert.mp (old _ (mem_of_mem_erase h) nx)).resolve_left nv
  have no : g 0 ∉ b.2 := by
    intro h
    have cap : deg b.1 (g 0) ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      have only : ∀ u ∈ b.1.filter (g 0 ∈ ·), u = D 0 ∨ u = D 3 :=
        fun _ hu => m.col.through_z m.host (base (mem_filter.mp hu).1) (mem_filter.mp hu).2
      have ne : ∀ u ∈ b.1.filter (g 0 ∈ ·), u ≠ D k := fun _ hu =>
        (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hb.1 (mem_filter.mp hu).1)))).1
      simp only [mem_insert,mem_singleton] at hk
      have := only _ he
      have := only _ hf
      have := ne _ he
      have := ne _ hf
      grind
    have hi := (show Valid b.1 b.1 b from ⟨Subset.refl _,Subset.refl _,hb.2.2⟩).degree h
    omega
  exact m.lifted hc base ⟨hb.2.1,hb.2⟩ no

end JSP621.Score.ColumnEdit
