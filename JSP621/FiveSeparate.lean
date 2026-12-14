module
public import JSP621.FiveMirror
public import JSP621.FiveOne
public import JSP621.FiveOverlap
public import JSP621.FiveDoubleRank

/-! Every fully essential F can be labeled with six separate arms.
Opposite pairs are disjoint for every such labeling. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}

theorem FiveHost.separate (h : FiveHost H N A) (a : FiveFrame N A g) :
    ∃ l, FiveFrame N A l ∧ doubles N A l = ∅ := by
  obtain ⟨l,b,eq|eq⟩ := h.normalize a
  · exact ⟨l,b,eq⟩
  exfalso
  apply b.no_single eq h.gap
  intro p f de
  obtain ⟨d03,d12⟩ := h.both_disjoint f de
  exact f.double_rank de d03 d12 (h.bad f)

theorem FiveHost.apart (h : FiveHost H N A) (a : FiveFrame N A g) (eq : doubles N A g = ∅) :
    Disjoint (offPair N A g 0) (offPair N A g 3) := by
  obtain ⟨_,_,he⟩ := a.single (i:=0) (by rw [a.groups_eq,eq];decide)
  obtain ⟨_,_,hf⟩ := a.single (i:=3) (by rw [a.groups_eq,eq];decide)
  exact (h.disjoint_arms a eq he hf (mem_insert_self _ _) (mem_insert_self _ _)).mono
    (subset_insert _ _) (subset_insert _ _)

theorem FiveHost.apart12 (h : FiveHost H N A) (a : FiveFrame N A g) (eq : doubles N A g = ∅) :
    Disjoint (offPair N A g 1) (offPair N A g 2) := by
  have r := a.rotated (k:=3) (by decide)
  have b := h.apart r (image_eq_empty.mp ((doubles_map N A g
    (rotation (k:=3) (by decide)) (by decide +kernel)).trans eq))
  simp only [offPair,armAt,Function.comp_apply,show rotate 3 0 = 1 by decide,
    show rotate 3 3 = 2 by decide] at b ⊢
  exact b

end JSP621.Score
