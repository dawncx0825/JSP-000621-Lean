module
public import JSP621.ColumnForm
public import JSP621.ColumnShort
public import JSP621.ColumnEstimate

/-! Components not incident to the row or the new constraint.
Their links survive only on deleted triples or uncompensated contacts. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset

noncomputable def outliers {α : Type*} [DecidableEq α] (K : System α) (V X : Finset α) :=
  (comps K).filter fun C => Disjoint (verts C) V ∧ X ∉ C
end JSP621.Score.ColumnEdit
end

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
local notation "S" => (outliers K V X)
variable (m : ColumnEdit H N A g K X E i j)
include m

theorem side (hc : C ∈ S) : C ⊂ J ∧ Disjoint (verts C) (verts A) := by
  obtain ⟨ck,dis,nx⟩ := mem_filter.mp hc
  have cs := (isClosedIn_of_mem_comps ck).1
  have xa : Disjoint (verts C) (verts A) := by
    apply disjoint_left.mpr
    intro u hu ha
    have hv := m.support (verts_mono cs hu)
    rw [m.col.support_core m.host] at hv
    exact disjoint_left.mp dis hu ((mem_union.mp hv).resolve_right
      (disjoint_left.mp (exterior_disjoint N A) ha))
  have old : C ⊆ N \ A := by
    intro e he
    have en := (m.old (cs he) (fun eq => nx (eq ▸ he))).1
    have et := (mem_insert.mp en).resolve_left fun eq => disjoint_left.mp dis
      (mem_verts_of_mem he (eq.symm ▸ mem_insert_self _ _)) (mem_insert_self _ _)
    exact original_edge (mem_filter.mp et).1 (fun h => disjoint_left.mp xa
      (mem_verts_of_mem he h) (m.col.point (by decide)).1)
  refine ⟨⟨fun _ he => mem_filter.mpr ⟨(mem_sdiff.mp (old he)).1,disjoint_singleton_right.mpr
    fun h => disjoint_left.mp xa (mem_verts_of_mem he h) (m.col.point m.ir).1⟩,?_⟩,xa⟩
  intro sub
  have ea := m.col.label.edge (show {6,0,1} ∈ five by decide)
  apply (mem_sdiff.mp (old (sub (mem_filter.mpr ⟨m.col.sub ea,?_⟩)))).2 ea
  apply disjoint_singleton_right.mpr
  intro hit
  obtain ⟨u,hu,eq⟩ := mem_image.mp hit
  have ui := m.col.inj ((show ({6,0,1} : Finset ℕ) ⊆ seven by decide) hu)
    ((show rim ⊆ seven by decide) m.ir) eq
  subst u
  rcases m.ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert hu <;> decide

theorem prior : ∃ R, Step J J R := by
  obtain ⟨cl,cr,co⟩ := m.col.del_ok i m.ir
  obtain ⟨R,hR⟩ := exists_maximizing J J
  have lt := (size_strict (del_strict (verts_mono m.col.sub (m.col.point m.ir).1))).trans_le m.host.sz
  exact ⟨R,cl.1,co,cr,fun C sc => m.host.first.smaller _ cl lt C sc.1,hR⟩

theorem price (hc : C ∈ comps K) : ∃ c : ℕ, (C ∈ S → Slots J C c) ∧
    6 * (value unitCost C - 2 * columnPair C X) + columnPair C X ≤
      2 * (∑ x ∈ verts C, (fee x : ℤ)) + 3 * (if C ∈ S then (c : ℤ) else columnPrice C (g 0) X) := by
  by_cases h : C ∈ S
  · obtain ⟨R,st⟩ := m.prior
    obtain ⟨s,far⟩ := m.side h
    have kn : ∀ e ∈ K, e.Nonempty := fun _ => m.no_empty
    obtain ⟨c,_,slots,hi,_⟩ := st.sharp (m.host.rim _ m.col.toFiveFrame _ m.ir) s
      (m.cr.component kn hc) (component_connected kn hc)
    have count : (incidences J C).card ≤ ∑ x ∈ verts C, fee x := by
      rw [incidences,incidence_degree]
      apply sum_le_sum
      intro x hx
      have := m.charge_deg hc hx (disjoint_left.mp far hx)
      rw [split_degree s.1] at this
      omega
    refine ⟨c,fun _ => slots,?_⟩
    simp [h,columnPair,(mem_filter.mp h).2.2,← Nat.cast_sum]
    omega
  have ns : ¬ (Disjoint (verts C) V ∧ X ∉ C) := fun t => h (mem_filter.mpr ⟨hc,t⟩)
  refine ⟨0,by simp [h],?_⟩
  rw [ite_eq_right h]
  by_cases mem : D 0 ∈ C
  · exact (m.bill hc ns (k:=3) (by decide) fun d => ⟨mem,d⟩).estimate
  exact (m.bill hc ns (k:=0) (by decide) fun d => (mem d).elim).estimate

theorem distant (hc : C ∈ S) (xc : x ∈ verts C) :
    Far K V X x ∧ x ∉ X := by
  obtain ⟨ck,sp⟩ := mem_filter.mp hc
  refine ⟨?_,fun xh => sp.2 ((isClosedIn_of_mem_comps ck).2 _ (m.kept.mpr
    (ne_empty_of_mem xh)) (not_disjoint_iff.mpr ⟨_,xh,xc⟩))⟩
  intro Z hd xd
  have eq : C = Z := Classical.byContradiction fun ne =>
    disjoint_left.mp (disjoint_verts_of_comps ck hd ne) xc xd
  exact eq ▸ sp

theorem cap (c : System α → ℕ) (slots : ∀ C ∈ S, Slots J C (c C)) (r s : ℕ)
    (re : ∀ x ∈ E \ X, Far K V X x → 1 ≤ r)
    (se : ∀ x ∈ P j \ X, Far K V X x → 1 ≤ s) :
    ∑ C ∈ S, c C ≤ ((F).card + r + s) - 1 := by
  rcases (S).eq_empty_or_nonempty with eq|ne
  · rw [eq,sum_empty];omega
  obtain ⟨cl,cr,co⟩ := m.col.del_ok i m.ir
  have ss : S ⊆ comps K := filter_subset _ _
  have hl := strict_matching co cl.1.edges_nonempty cr _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (ss hc),(m.side hc).1⟩)
    (fun _ hc _ hd => disjoint_verts_of_comps (ss hc) (ss hd))
    (fun _ hc => (slots _ hc).capacity)
  let U := if 1 ≤ r then ({E} : System α) else ∅
  let W := if 1 ≤ s then ({insert (g j) (P j)} : System α) else ∅
  have uc : U.card ≤ r := by unfold U; split <;> simp_all only [card_singleton,card_empty] <;> omega
  have wc : W.card ≤ s := by unfold W; split <;> simp_all only [card_singleton,card_empty] <;> omega
  have en : ∀ e ∈ (S).biUnion (links J), e ∈ N \ A ∧ e.image (fold g) ∈ F ∪ U ∪ W := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨ej,x,hx⟩ := mem_filter.mp ec
    obtain ⟨xe,xc⟩ := mem_inter.mp hx
    obtain ⟨far,nx⟩ := m.distant hc xc
    have xa := disjoint_left.mp (m.side hc).2 xc
    have na : e ∉ A := fun h => xa (mem_verts_of_mem h xe)
    have out : x ∈ e.image (fold g) := mem_image.mpr ⟨_,xe,ite_eq_right
      (fun (eq : x = g 3) => xa (eq.symm ▸ (m.col.point (by decide)).1))⟩
    refine ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ej).1).1,na⟩,?_⟩
    rcases mem_insert.mp (m.fold_mem (mem_sdiff.mp ej).1 na) with other|old
    · rw [other] at out ⊢
      have xp := (mem_insert.mp out).resolve_left (fun eq => xa (eq.symm ▸ (m.col.point m.jr).1))
      exact mem_union_right _ (by simp [W,se x (mem_sdiff.mpr ⟨xp,nx⟩) far])
    apply mem_union_left
    by_cases eq : e.image (fold g) = E
    · rw [eq] at out ⊢
      exact mem_union_right _ (by simp [U,re x (mem_sdiff.mpr ⟨out,nx⟩) far])
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,old⟩,?_⟩)
    intro ek
    have ec := (isClosedIn_of_mem_comps (ss hc)).2 _ ek (not_disjoint_iff.mpr ⟨_,out,xc⟩)
    have fix : ∀ y ∈ e, fold g y = id y := by
      intro y hy
      apply ite_eq_right
      intro eq
      exact disjoint_left.mp (m.side hc).2 (mem_verts_of_mem ec
        (mem_image.mpr ⟨y,hy,ite_eq_left eq⟩)) (m.col.point (by decide : 0 ∈ rim)).1
    exact (mem_sdiff.mp ej).2 ((image_congr fix).trans image_id ▸ ec)
  have le : ((S).biUnion (links J)).card ≤ (F ∪ U ∪ W).card :=
    card_le_card_of_injOn (Finset.image (fold g)) (fun _ h => (en _ h).2)
      (fun _ h _ k => m.fold_inj (en _ h).1 (en _ k).1)
  exact Nat.le_sub_one_of_lt (hl.trans_le (le.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left uc _)) wc))))

end JSP621.Score.ColumnEdit
