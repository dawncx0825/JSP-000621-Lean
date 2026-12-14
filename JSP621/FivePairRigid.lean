module
public import JSP621.FiveRows

/-! A missing top row would leave a pendant pair attached at one
old vertex. Criticality rules this out by changing one point of a
minimum transversal after deletion of the neighbouring edge. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N A K : System α} {g : ℕ → α}
  {w u v : α} {e q : Finset α}

theorem no_pendant (ck : Critical K) (kn : ∀ b ∈ K, b.Nonempty)
    (qk : q ∈ K) (ek : e ∈ K) (ne : q ≠ e) (we : w ∈ e) (wq : w ∈ q)
    (only : ∀ b ∈ K, ∀ z ∈ b, z ∈ q → b = q ∨ z = w) : False := by
  obtain ⟨U,tu,_⟩ := exists_tauSet (E := K.erase e) (fun b hb => kn b (mem_of_mem_erase hb))
  obtain ⟨z,hz⟩ := tu.1 q (mem_erase.mpr ⟨ne,qk⟩)
  obtain ⟨zq,zu⟩ := mem_inter.mp hz
  have cov : IsTransversal K (insert w (U.erase z)) := by
    intro b hb
    by_cases wb : w ∈ b
    · exact ⟨w,mem_inter.mpr ⟨wb,mem_insert_self _ _⟩⟩
    have be : b ≠ e := fun eq => wb (eq.symm ▸ we)
    obtain ⟨y,hy⟩ := tu.1 b (mem_erase.mpr ⟨be,hb⟩)
    obtain ⟨yb,yu⟩ := mem_inter.mp hy
    refine ⟨y,mem_inter.mpr ⟨yb,mem_insert_of_mem (mem_erase.mpr ⟨?_,yu⟩)⟩⟩
    rintro rfl
    exact wb ((only _ hb _ yb zq).elim (fun eq => eq.symm ▸ wq) (fun eq => eq ▸ yb))
  have bound := (tau_le_card cov).trans (card_insert_le _ _)
  rw [card_erase_of_mem zu] at bound
  have := card_pos.mpr (show U.Nonempty from ⟨z,zu⟩)
  have := tu.2
  have := ck _ ek
  omega

local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)
variable (a : FiveFrame N A g)
include a

theorem pair_common_live (hw : w ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A) : w ∈ verts D := by
  have high := a.outside_high (mem_sdiff.mp hf).1
    ⟨g 0,mem_inter.mpr ⟨by simp,a.label.vertex (by decide)⟩⟩ (by simp) hw
  by_contra no
  have sub : N.filter (w ∈ ·) ⊆ {{g 0,w,u},{g 3,w,v}} := by
    intro e he
    obtain ⟨en,we⟩ := mem_filter.mp he
    have na : e ∈ N \ A := mem_sdiff.mpr ⟨en,fun h => hw (mem_verts_of_mem h we)⟩
    by_cases ze : g 0 ∈ e
    · exact mem_insert.mpr (Or.inl ((a.arm (i:=0) (by decide)).unique ⟨na,ze⟩ ⟨hf,by simp⟩))
    by_cases te : g 3 ∈ e
    · exact mem_insert_of_mem (mem_singleton.mpr
        ((a.arm (i:=3) (by decide)).unique ⟨na,te⟩ ⟨hl,by simp⟩))
    exact (no (mem_verts_of_mem (show e ∈ D from mem_filter.mpr ⟨na,
      by simp [disjoint_right,ze,te]⟩) we)).elim
  have low : deg N w ≤ 2 := (card_le_card sub).trans card_le_two
  omega

theorem pair_top (hw : w ∉ verts A) (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (hk : K ⊆ M) (ck : Critical K) (rk : R ⊆ K) : top g ∈ K := by
  by_contra nt
  obtain ⟨e,ed,we⟩ := in_verts_iff.mp (pair_common_live a hw hf hl)
  have qk : Q ∈ K := rk (mem_insert_self _ _)
  have ne : Q ≠ e := fun eq => disjoint_left.mp (mem_filter.mp ed).2
    (eq ▸ (show g 3 ∈ Q by simp)) (by simp)
  obtain ⟨_,_,_,low,only,-⟩ := pair_load a hw
  apply no_pendant ck (cl.1.mono hk).edges_nonempty qk (rk (mem_insert_of_mem ed)) ne we (by simp)
  intro b hb z zb zq
  simp only [mem_insert,mem_singleton] at zq
  rcases zq with rfl|rfl|rfl
  · exact Or.inl (card_le_one.mp low _ (mem_filter.mpr ⟨hk hb,zb⟩) _
      (mem_filter.mpr ⟨hk qk,by simp⟩))
  · exact Or.inl ((only b (hk hb) zb).resolve_left fun eq => nt (by rw [eq] at hb;exact hb))
  exact Or.inr rfl

theorem pair_rows (hw : w ∉ verts A) (hk : K ⊆ M) :
    top g ∉ insert (bot g) R ∧ bot g ∉ R ∧ (bot g ∉ K → g 6 ∉ verts K) := by
  have six := (pair_load a hw).2.2.1
  have tb : top g ≠ bot g := by
    have x : g 0 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
    have y : g 0 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
    have z : g 0 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
    intro eq
    have : g 0 ∈ bot g := eq ▸ (show g 0 ∈ top g by simp [top])
    simp [bot,x,y,z] at this
  have tq : top g ≠ Q := by
    intro eq
    exact (pair_load a hw).2.2.2.2.2 (show w ∈ top g from by rw [eq];simp)
  have bq : bot g ≠ Q := by
    intro eq
    have : w ∈ bot g := by rw [eq];simp
    have ba : bot g ∈ A := by
      simpa only [bot,image_insert,image_singleton] using a.label.edge (show {6,4,5} ∈ five by decide)
    exact hw (mem_verts_of_mem ba this)
  refine ⟨fun h => ?_,fun h => ?_,fun nb vk => ?_⟩
  · have td := (mem_insert.mp ((mem_insert.mp h).resolve_left tb)).resolve_left tq
    exact disjoint_left.mp (mem_filter.mp td).2 (mem_insert_self _ _) (by simp)
  · have bd := (mem_insert.mp h).resolve_left bq
    exact a.no_hub (mem_filter.mp bd).1 (mem_insert_self _ _)
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp vk
  have bm : bot g ∈ M := mem_insert_of_mem (mem_insert_self _ _)
  have eq : e = bot g := card_le_one.mp six _ (mem_filter.mpr ⟨hk he,xe⟩) _
    (mem_filter.mpr ⟨bm,mem_insert_self _ _⟩)
  exact nb (eq ▸ he)

theorem pair_rigid (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (val : value unitCost N = 3)
    (hk : K ⊆ M) (ck : Critical K) (tk : tau K = tau M) :
    K = M ∧ value unitCost K = 2 ∧ (special g K).card = 2 ∧
    ∀ C ∈ comps K, top g ∈ C → bot g ∉ C := by
  obtain ⟨tr,br,miss⟩ := pair_rows a hw hk
  have lo := pair_budget a hw hu hf hl val cl
  have hi := pair_aggregate a first sz hw hu hf hl cl rob hk ck
  obtain ⟨rk,_,vm,h⟩ := row_tight tr br miss hk tk lo hi
  obtain ⟨eq,n⟩ := h (pair_top a hw hf hl cl hk ck rk)
  exact ⟨eq,by rw [eq];exact vm,n,special_separate n⟩

theorem pair_split (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (val : value unitCost N = 3) :
    Critical M ∧ value unitCost M = 2 ∧ (special g M).card = 2 ∧
    ∀ C ∈ comps M, top g ∈ C → bot g ∉ C := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  obtain ⟨eq,data⟩ := pair_rigid a first sz hw hu hf hl cl rob val hk ck tk
  subst K
  exact ⟨ck,data⟩
end JSP621.Score.Five
