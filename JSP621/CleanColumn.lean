module
public import JSP621.RimClean
public import JSP621.FiveSeparate

/-! Pass from cyclic positions back to the labels of the five-edge
copy. Positions 2 and 5 give the last column 45. The only possible
unwitnessed pair is 03. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Exterior FiveFrame
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}

def linkedPairs : System ℕ := {{1,2},{1,4},{3,4},{0,5},{2,5}}

structure CleanColumn (N A : System α) (g : ℕ → α) : Prop extends FiveFrame N A g where
  single_eq : doubles N A g = ∅
  high45 : 4 ≤ rank (del N (verts A)) (offPair N A g 4 ∪ offPair N A g 5)
  apart : ∀ i ∈ ({4,5} : Finset ℕ), ∀ j ∈ Obstruction.rim, i ≠ j →
    Disjoint (offPair N A g i) (offPair N A g j)
  witness : ∀ i j : ℕ, {i,j} ∈ linkedPairs →
    rank (del N (verts A)) (offPair N A g i ∪ offPair N A g j) = 3 ∧
    ∃ W ⊆ del N (verts A), Realized W (offPair N A g i) (offPair N A g j)
  meet03 : Meet (del N (verts A)) (offPair N A g 0) (offPair N A g 3)

private def idx (i : Fin 6) := cycleIndex i.val

private theorem idx_table :
    (∀ i : Fin 6, idx i ∈ Obstruction.rim) ∧ (∀ j ∈ Obstruction.rim, ∃ i : Fin 6, idx i = j) ∧
    (∀ i j : Fin 6, idx i = idx j → i = j) ∧
    (∀ i j : Fin 6, rotate i.val (idx j) = idx (i+j)) ∧
    (∀ k : Fin 6, k.val ∈ Obstruction.rim ∧ Obstruction.rim.image (rotate k.val) = Obstruction.rim) ∧
    (∀ k : Fin 6, idx k ∈ ({4,5} : Finset ℕ) → k ∈ ({2,5} : Finset (Fin 6))) ∧
    ∀ i j : Fin 6, {idx i,idx j} ∈ linkedPairs →
      (i ≠ 0 ∧ j = i+1) ∨ (j ≠ 0 ∧ i = j+1) := by
  decide +kernel

private theorem idx_mem {i j : ℕ} (h : {i,j} ∈ linkedPairs) : i ∈ Obstruction.rim ∧ j ∈ Obstruction.rim := by
  have sub := (show ∀ Q ∈ linkedPairs, Q ⊆ Obstruction.rim by decide) _ h
  exact ⟨sub (by simp),sub (by simp)⟩

local notation "B" => (del N (verts A))
local notation "P" => (offPair N A g)

theorem FiveHost.clean (h : FiveHost H N A) (a : FiveFrame N A g) (eq : doubles N A g = ∅)
    (meet : ∀ σ, Label five five σ → Obstruction.rim.image σ = Obstruction.rim →
      Meet B (P (σ 0)) (P (σ 3))) : ∃ l : ℕ → α, CleanColumn N A l := by
  obtain ⟨inside,onto,inj,shift,rot,col,wit⟩ := idx_table
  have single : ∀ i ∈ Obstruction.rim, {i} ∈ groups N A g := by rw [a.groups_eq,eq];decide
  let p : Fin 6 → Finset α := fun i => P (idx i)
  have all : (univ : Finset (Fin 6)).biUnion p = Obstruction.rim.biUnion P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨idx i,inside i,hi⟩
    intro hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,rfl⟩ := onto _ hj
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have total : 5 ≤ spanRank B p univ := by
    rw [spanRank,all]
    exact a.rank_lower h.gap single
  have sz : ∀ i, (p i).card = 2 := fun i => (a.single (single _ (inside i))).1
  have cl := a.exterior_class
  have sr := fun i => rank_pair cl.1 cl.2.1 (sz i)
  have distinct : Function.Injective p := by
    intro i j same
    exact inj _ _ (by_contra fun ne => a.distinct (single _ (inside i))
      (single _ (inside j)) ne same)
  have names (u k : Fin 6) : offPair N A (g ∘ rotate u.val) (idx k) = p (u+k) := by
    change P (rotate u.val (idx k)) = P (idx (u+k))
    rw [shift]
  have adj : ∀ i, Meet B (p i) (p (i+1)) := by
    intro i
    have m := meet _ (rotation (rot i).1) (rot i).2
    change Meet B (P (rotate i.val (idx 0))) (P (rotate i.val (idx 1))) at m
    rw [shift,shift,add_zero] at m
    exact m
  obtain ⟨u,large,clear,edges⟩ := Six.clean_rotation total sz sr distinct adj
  let l := g ∘ rotate u.val
  have b : FiveFrame N A l := a.rotated (rot u).1
  have none : doubles N A l = ∅ := image_eq_empty.mp
    ((doubles_map N A g (rotation (rot u).1) (rot u).2).trans eq)
  refine ⟨l,b,none,?_,?_,?_,meet _ (rotation (rot u).1) (rot u).2⟩
  · change 4 ≤ rank B (offPair N A (g ∘ rotate u.val) (idx 2) ∪
      offPair N A (g ∘ rotate u.val) (idx 5))
    rw [names,names]
    simp only [Six.col,spanRank,biUnion_insert,singleton_biUnion,add_assoc] at large
    exact large
  · intro i hi j hj ne
    obtain ⟨k,rfl⟩ := onto i ((show ({4,5} : Finset ℕ) ⊆ Obstruction.rim by decide) hi)
    obtain ⟨m,rfl⟩ := onto j hj
    have mem : u+k ∈ ({u+2,u+2+3} : Finset (Fin 6)) := by
      have := col k hi
      simp only [mem_insert,mem_singleton] at this ⊢
      rcases this with rfl|rfl
      · exact Or.inl rfl
      right;rw [add_assoc];rfl
    unfold l
    rw [names,names]
    exact clear _ mem _ (fun q => ne (congrArg idx (add_left_cancel q)))
  intro i j ij
  obtain ⟨ir,jr⟩ := idx_mem ij
  obtain ⟨k,rfl⟩ := onto i ir
  obtain ⟨m,rfl⟩ := onto j jr
  unfold l
  rw [names,names]
  rcases wit k m ij with ⟨ne,rfl⟩|⟨ne,rfl⟩
  · rw [← add_assoc]
    exact edges _ (fun q => ne (add_left_cancel (q.trans (add_zero u).symm)))
  rw [← add_assoc,union_comm]
  obtain ⟨r,W,s,d⟩ := edges (u+m) (fun q => ne (add_left_cancel (q.trans (add_zero u).symm)))
  exact ⟨r,W,s,d.symm⟩

end JSP621.Score
