module
public import JSP621.FivePairRigid
public import JSP621.FiveRotate

/-! For a single double arm the pair replacement is impossible
if the arm crosses the two rows or if one endpoint is consumed
and the other is on the bottom row. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {w u v : α} {e : Finset α} {i j : ℕ}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "M" => pair N A g w
variable (a : FiveFrame N A g)
include a

theorem double_trace (he : e ∈ N \ A) (hi : i ∈ rim) (hj : j ∈ rim) (ne : i ≠ j)
    (ie : g i ∈ e) (je : g j ∈ e) : {i,j} ∈ doubles N A g := by
  have sub : ({i,j} : Finset ℕ) ⊆ track g e :=
    insert_subset (mem_filter.mpr ⟨hi,ie⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,je⟩))
  have group := group_iff.mpr ⟨⟨_,sub (mem_insert_self _ _)⟩,e,he,rfl⟩
  have sh := a.shape group
  have len := card_pair ne
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact mem_filter.mpr ⟨eq.symm ▸ group,len⟩

theorem pair_cross (cl : ClassQ M)
    (split : ∀ C ∈ comps M, top g ∈ C → bot g ∉ C)
    (hg : {i,j} ∈ doubles N A g) (hi : i ∈ ({1,2} : Finset ℕ))
    (hj : j ∈ ({4,5} : Finset ℕ)) : False := by
  obtain ⟨p,pa,pe,te⟩ := a.double_arm hg
  let b := insert p (({i,j} : Finset ℕ).image g)
  have bd : b ∈ D := by
    refine mem_filter.mpr ⟨pe,disjoint_right.mpr ?_⟩
    intro z hz zb
    have lo : ∀ k ∈ ({0,3} : Finset ℕ), g k ∉ b := by
      intro k hk kb
      have t : k ∈ track g b := mem_filter.mpr ⟨(show ({0,3} : Finset ℕ) ⊆ rim by decide) hk,kb⟩
      rw [te] at t
      simp only [mem_insert,mem_singleton] at t hi hj hk
      omega
    exact (mem_insert.mp hz).elim (fun eq => lo 0 (by simp) (eq ▸ zb))
      (fun h => lo 3 (by simp) (mem_singleton.mp h ▸ zb))
  have bm : b ∈ M := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem bd))
  obtain ⟨C,hc,bc⟩ := mem_biUnion.mp (show b ∈ (comps M).biUnion id by
    rw [biUnion_comps cl.1.edges_nonempty];exact bm)
  have iC : g i ∈ verts C := mem_verts_of_mem bc (by simp [b])
  have jC : g j ∈ verts C := mem_verts_of_mem bc (by simp [b])
  have it : g i ∈ top g := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [top]
  have jb : g j ∈ bot g := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> simp [bot]
  have closed := (isClosedIn_of_mem_comps hc).2
  exact split _ hc (closed _ (mem_insert_self _ _) (not_disjoint_iff.mpr ⟨_,it,iC⟩))
    (closed _ (mem_insert_of_mem (mem_insert_self _ _)) (not_disjoint_iff.mpr ⟨_,jb,jC⟩))

theorem pair_short (hw : w ∉ verts A) (cl : ClassQ M) (ck : Critical M)
    (eq : doubles N A g = {{3,4}}) : False := by
  obtain ⟨p,pa,pe,te⟩ := a.double_arm (show {3,4} ∈ doubles N A g by rw [eq];simp)
  have gone : ∀ e ∈ D, g 4 ∉ e := by
    intro e he ee
    obtain ⟨en,ed⟩ := mem_filter.mp he
    have same := (a.arm (i:=4) (by decide)).unique ⟨en,ee⟩ ⟨pe,by simp⟩
    exact disjoint_left.mp ed (same.symm ▸ (show g 3 ∈ insert p (({3,4} : Finset ℕ).image g)
      from by simp)) (by simp)
  obtain ⟨r,⟨hr,fr⟩,_⟩ := a.arm (i:=5) (by decide)
  have rd : r ∈ D := by
    refine mem_filter.mpr ⟨hr,disjoint_right.mpr ?_⟩
    intro x hx xr
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · have := double_trace a hr (i:=0) (j:=5) (by decide) (by decide) (by decide) xr fr
      rw [eq] at this
      exact (by decide : ({0,5} : Finset ℕ) ∉ ({{3,4}} : System ℕ)) this
    have := double_trace a hr (i:=3) (j:=5) (by decide) (by decide) (by decide) xr fr
    rw [eq] at this
    exact (by decide : ({3,5} : Finset ℕ) ∉ ({{3,4}} : System ℕ)) this
  have wo : ∀ i ∈ seven, w ≠ g i := fun _ hi n => hw (n.symm ▸
    a.label.vertex ((show seven ⊆ verts five by decide) hi))
  have low : ∀ e ∈ M, e ≠ bot g → ∀ i ∈ ({4,6} : Finset ℕ), g i ∉ e := by
    intro e he ne i hi ie
    have h0 : g i ≠ g 0 := pair_ne a ((show ({4,6} : Finset ℕ) ⊆ seven by decide) hi)
      (by decide) (by rintro rfl; simp at hi)
    have h1 : g i ≠ g 1 := pair_ne a ((show ({4,6} : Finset ℕ) ⊆ seven by decide) hi)
      (by decide) (by rintro rfl; simp at hi)
    have h2 : g i ≠ g 2 := pair_ne a ((show ({4,6} : Finset ℕ) ⊆ seven by decide) hi)
      (by decide) (by rintro rfl; simp at hi)
    have h3 : g i ≠ g 3 := pair_ne a ((show ({4,6} : Finset ℕ) ⊆ seven by decide) hi)
      (by decide) (by rintro rfl; simp at hi)
    have nw := (wo i ((show ({4,6} : Finset ℕ) ⊆ seven by decide) hi)).symm
    simp only [pair,mem_insert] at he
    rcases he with rfl|rfl|rfl|he
    · simp [h0,h1,h2] at ie
    · exact ne rfl
    · simp [h0,h3,nw] at ie
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact gone _ he ie
    exact a.no_hub (mem_filter.mp he).1 ie
  apply no_pendant ck cl.1.edges_nonempty (show bot g ∈ M from mem_insert_of_mem (mem_insert_self _ _))
    (show r ∈ M from mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem rd)))
    (fun n => a.no_hub hr (n ▸ (show g 6 ∈ bot g from by simp [bot]))) fr (by simp [bot])
  intro e he x xe xb
  by_cases ne : e = bot g
  · exact Or.inl ne
  simp only [bot,mem_insert,mem_singleton] at xb
  exact Or.inr (xb.resolve_left (fun n => low _ he ne 6 (by simp) (n ▸ xe))
    |>.resolve_left (fun n => low _ he ne 4 (by simp) (n ▸ xe)))
end JSP621.Score.Five
