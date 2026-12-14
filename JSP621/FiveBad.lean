module
public import JSP621.FiveCount
public import JSP621.FiveModelSum
public import JSP621.FiveModelFinal
public import JSP621.FivePerfect
public import JSP621.RimRobust

/-! Every opposite identification of an essential five-edge copy
is inadmissible. This includes the surviving double-arm patterns. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction Five
variable {α : Type*} [DecidableEq α] {H N A G : System α} {g : ℕ → α} {T : Finset α}

theorem FiveFrame.model_bad (a : FiveFrame N A g) (h : FirstQ H) (sn : size N ≤ size H)
    (sr : ClassQ (N \ A)) (rob : Robust N) (val : value unitCost N = 3) :
    ¬ ClassQ (model N A g) := by
  intro cl
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have high := budget a val cl
  obtain ⟨hi,tie⟩ := model_sum a h sn cl sr rob hk ck
  obtain ⟨eq,co⟩ := model_rigid a cl hk tk high hi tie
  exact model_final a h sn cl rob (eq ▸ ck) co high

structure FiveHost (H N A : System α) : Prop where
  first : FirstQ H
  sz : size N ≤ size H
  rob : Robust N
  val : value unitCost N = 3
  sr : ClassQ (N \ A)
  gap : ∀ C ⊆ N, C.Nonempty → C.card + 1 ≤ (verts C).card
  rim : ∀ g, FiveFrame N A g → ∀ i ∈ Obstruction.rim, Robust (del N {g i})

theorem FiveFrame.host (a : FiveFrame (insert T G) A g) (d : TerminalTriple H G T)
    (h : FirstQ H) (rob : Robust (insert T G))
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x})) :
    FiveHost H (insert T G) A := by
  have cp : Copy A := ⟨five,by simp,g,a.label⟩
  have ta := d.essential a.sub (cp.not_class (Subset.refl _))
  have sr := d.old.sub (show insert T G \ A ⊆ G from fun e he =>
    (mem_insert.mp (mem_sdiff.mp he).1).resolve_left (fun eq => (mem_sdiff.mp he).2 (eq.symm ▸ ta)))
  exact ⟨h,by have := d.small;omega,rob,d.val,sr,fun _ s => d.gap s,
    fun _ b _ hi => b.rim_robust d h rob ok hi⟩

theorem FiveHost.bad (h : FiveHost H N A) (a : FiveFrame N A g) :
    ¬ ClassQ (model N A g) := a.model_bad h.first h.sz h.sr h.rob h.val

theorem FiveHost.normalize (h : FiveHost H N A) (a : FiveFrame N A g) :
    ∃ l : ℕ → α, FiveFrame N A l ∧
      (FiveFrame.doubles N A l = ∅ ∨ FiveFrame.doubles N A l = {{0,3}}) :=
  a.normalize h.first h.sz h.rob h.val
end JSP621.Score
