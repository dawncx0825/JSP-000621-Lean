module
public import JSP621.ColumnShort
public import JSP621.WitnessBridges

/-! A separated pair forces two different deletions. On each side
use a witness avoiding the shortened edge. If that arm remains, one
of the deleted edges must contain the corresponding endpoint. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Block Obstruction FiveFrame Five Merge
variable {α : Type*} [DecidableEq α] {N A H W K C : System α} {g : ℕ → α}
  {i j : ℕ} {e f : Finset α} {x y r s w : α}

def post (g : ℕ → α) (i : ℕ) := if i = 3 then g 0 else g i
def spoke (N A : System α) (g : ℕ → α) (i : ℕ) := insert (post g i) (offPair N A g i)
def missing (N A : System α) (g : ℕ → α) (e : Finset α) (K : System α) :=
  ((trimmed N A g).erase e) \ K

local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => spoke N A g
local notation "I" => ({0,1,2,3} : Finset ℕ)

theorem port (g : ℕ → α) (hi : i ∈ I) : post g i ∈ top g := by
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [top,post]

variable (d : CleanColumn N A g)
include d

theorem spoke_mem (hi : i ∈ I) : D i ∈ T := by
  have ir := (show I ⊆ rim by decide) hi
  obtain ⟨_,dis,old⟩ := d.single (d.sing _ ir)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨_,old,?_⟩,?_⟩
  · have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
      ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
    have eq : g i = g 3 ↔ i = 3 :=
      ⟨fun h => d.inj ((show rim ⊆ seven by decide) ir) (by decide) h,congrArg _⟩
    rw [spoke,image_insert,(image_congr fix).trans image_id,post,send];simp only [eq]
  have ib : post g i ∉ bot g := by
    have pv := port g hi
    simp only [top,mem_insert,mem_singleton] at pv
    simp only [bot,mem_insert,mem_singleton]
    rintro (m|m|m) <;> rcases pv with h|h|h <;>
      exact (pair_ne d.toFiveFrame (by decide) (by decide) (by decide)) (h.symm.trans m)
  rw [spoke,disjoint_insert_left]
  exact ⟨ib,dis.mono_right (fun _ hx => ((model_load d.toFiveFrame).2 _ (mem_union_right _ hx)).1)⟩

theorem spoke_out (hi : i ∈ I) : D i ∉ B := fun he =>
  disjoint_left.mp (mem_filter.mp he).2 (mem_insert_self _ _) (d.top_sub (port g hi))

theorem spoke_eq (hi : i ∈ I) : D i \ verts A = P i := by
  ext x
  rw [mem_sdiff,spoke,mem_insert]
  exact ⟨fun p => p.1.resolve_left (fun eq => p.2 (eq.symm ▸ d.top_sub (port g hi))),
    fun xp => ⟨Or.inr xp,(mem_sdiff.mp xp).2⟩⟩

theorem spoke_inj (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : D i ≠ D j := by
  have sub : I ⊆ rim := by decide
  intro same
  apply d.distinct (d.sing _ (sub hi)) (d.sing _ (sub hj)) ne
  rw [←d.spoke_eq hi,←d.spoke_eq hj,same]

theorem one_cut (hi : i ∈ I) (eb : e ∈ B)
    (wb : W ⊆ B) (dW : Exterior.Realized W (P j) (P i)) (no : e ∉ W)
    (xp : x ∈ P j) (xc : x ∈ verts C) (hc : IsClosedIn K C) (sep : Disjoint (verts C) V)
    (small : (missing N A g e K).card ≤ 1) :
    ∃ u ∈ missing N A g e K, u = D i ∨ (u ∈ B ∧ x ∈ u) := by
  by_cases dk : D i ∈ K
  case neg =>
    exact ⟨D i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => d.spoke_out hi (eq.symm ▸ eb),
      d.spoke_mem hi⟩,dk⟩,Or.inl rfl⟩
  have sub : W \ K ⊆ missing N A g e K := by
    intro u hu
    obtain ⟨uw,uk⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => no (eq ▸ uw),d.exterior_sub (wb uw)⟩,uk⟩
  have sm := (card_le_card sub).trans small
  obtain ⟨u,uw,xu⟩ := in_verts_iff.mp (mem_sdiff.mp (dW.symm.witness.terminals xp)).1
  by_cases uk : u ∈ K
  case neg => exact ⟨u,sub (mem_sdiff.mpr ⟨uw,uk⟩),Or.inr ⟨wb uw,xu⟩⟩
  have close := dW.closed sm hc (mem_verts_of_mem (mem_inter.mpr ⟨uw,uk⟩) xu) xc
  obtain ⟨v,hv,_,z,hz⟩ := dW.bridge sm
  have dc := hc.2 _ dk (not_disjoint_iff.mpr ⟨z,mem_insert_of_mem (mem_inter.mp hz).2,
    mem_verts_of_mem (close hv) (mem_inter.mp hz).1⟩)
  exact (disjoint_left.mp sep (mem_verts_of_mem dc (mem_insert_self _ _)) (port g hi)).elim

theorem few_cuts (h : FiveHost H N A) (xp : x ∈ P 4) (yp : y ∈ P 5) (sp : s ∈ P 5)
    (eb : e ∈ B) (xe : x ∈ e) (ye : y ∈ e)
    (hc : C ∈ comps K) (pc : {x,y} ∈ C)
    (small : (missing N A g e K).card ≤ 1) :
    ¬ Disjoint (verts C) V ∧ ((missing N A g e K).card = 0 → ¬ Far K V {x,y} s) := by
  obtain ⟨⟨i,ii,W,wb,dW,nw⟩,⟨j,jj,R,rb,dR,nr⟩⟩ := d.avoiding h xe ye xp yp
  have cl := isClosedIn_of_mem_comps hc
  have xc : x ∈ verts C := mem_verts_of_mem pc (by simp)
  have yc : y ∈ verts C := mem_verts_of_mem pc (by simp)
  have hi := (show ({1,3} : Finset ℕ) ⊆ I by decide) ii
  have hj := (show ({0,2} : Finset ℕ) ⊆ I by decide) jj
  constructor
  · intro sep
    obtain ⟨u,hu,ou⟩ := d.one_cut hi eb wb dW nw xp xc cl sep small
    obtain ⟨v,hv,ov⟩ := d.one_cut hj eb rb dR nr yp yc cl sep small
    have same := card_le_one.mp small _ hu _ hv
    subst v
    rcases ou with rfl|⟨ub,xu⟩ <;> rcases ov with eq|⟨vb,yv⟩
    · exact d.spoke_inj hi hj ((show ∀ i ∈ ({1,3} : Finset ℕ),
        ∀ j ∈ ({0,2} : Finset ℕ), i ≠ j by decide) _ ii _ jj) eq
    · exact d.spoke_out hi vb
    · exact d.spoke_out hj (eq ▸ ub)
    have neq := (mem_erase.mp (mem_sdiff.mp hu).1).1
    have xy := card_le_one.mp (d.lin.linear _ (mem_filter.mp ub).1 _ (mem_filter.mp eb).1 neq)
      _ (mem_inter.mpr ⟨xu,xe⟩) _ (mem_inter.mpr ⟨yv,ye⟩)
    exact disjoint_left.mp (d.apart 4 (by decide) 5 (by decide) (by decide)) xp (xy.symm ▸ yp)
  intro zero far
  have rk : R ⊆ K := by
    intro u hu
    by_contra nk
    have hit : u ∈ missing N A g e K := mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun eq => nr (eq ▸ hu),d.exterior_sub (rb hu)⟩,nk⟩
    exact notMem_empty _ (card_eq_zero.mp zero ▸ hit)
  have sub := subset_inter (Subset.refl R) rk
  have yp' := (mem_sdiff.mp (dR.symm.witness.terminals yp)).1
  have rc := dR.closed (by simp [sdiff_eq_empty_iff_subset.mpr rk]) cl
    (verts_mono sub yp') yc
  exact (far _ hc (verts_mono (sub.trans rc)
    (mem_sdiff.mp (dR.symm.witness.terminals sp)).1)).2 pc

end JSP621.Score.CleanColumn
