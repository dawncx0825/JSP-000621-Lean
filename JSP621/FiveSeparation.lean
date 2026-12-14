module
public import JSP621.FiveDoublePair

/-! After separation the exterior supplies a two-colouring. The
common point is on the side of 1 and the opposite ports 4,5 are
on the other side. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction FiveFrame Merge
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}
  {w u v : α} {L e : Finset α}
local notation "M" => pair N A g w
local notation "O" => (N \ A)
local notation "R" => merged (N \ A) (g 1) (g 4)

structure Separation (N A : System α) (g : ℕ → α) (w : α) (L : Finset α) : Prop where
  single : doubles N A g = ∅
  inW : w ∈ L
  in1 : g 1 ∈ L
  out0 : g 0 ∉ L
  out4 : g 4 ∉ L
  out5 : g 5 ∉ L
  mono : ∀ e ∈ N \ A, g 0 ∉ e → g 3 ∉ e → ∀ t ∈ e, ∀ u ∈ e, (t ∈ L ↔ u ∈ L)

variable (a : FiveFrame N A g)
include a

theorem separated (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ O) (hl : {g 3,w,v} ∈ O)
    (rob : Robust (del N {g 0})) (val : value unitCost N = 3)
    (single : doubles N A g = ∅) : ∃ L, Separation N A g w L := by
  have cl := pair_class a hw fun e he h1 h2 => by
    have := double_trace a he (i:=1) (j:=2) (by decide) (by decide) (by decide) h1 h2
    rw [single] at this
    exact notMem_empty _ this
  have split := (pair_split a first sz hw hu hf hl cl rob val).2.2.2
  have tm : top g ∈ M := mem_insert_self _ _
  have bm : bot g ∈ M := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨C,hc,tc⟩ := mem_biUnion.mp (show top g ∈ (comps M).biUnion id by
    rw [biUnion_comps cl.1.edges_nonempty];exact tm)
  have closed := (isClosedIn_of_mem_comps hc).2
  have out : ∀ t ∈ bot g, t ∉ verts C := fun _ ht h =>
    split _ hc tc (closed _ bm (not_disjoint_iff.mpr ⟨_,ht,h⟩))
  have qc : {g 3,g 0,w} ∈ C := closed _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_insert_self _ _))) (not_disjoint_iff.mpr
      ⟨g 0,by simp,mem_verts_of_mem tc (mem_insert_self _ _)⟩)
  refine ⟨(verts C).erase (g 0),single,mem_erase.mpr ⟨fun eq => hw
    (eq.symm ▸ a.label.vertex (by decide)),mem_verts_of_mem qc (by simp)⟩,
    mem_erase.mpr ⟨pair_ne a (by decide) (by decide) (by decide),
      mem_verts_of_mem tc (by simp [top])⟩,notMem_erase _ _,
    fun h => out _ (by simp [bot]) (mem_erase.mp h).2,
    fun h => out _ (by simp [bot]) (mem_erase.mp h).2,?_⟩
  intro e he n0 n3 t te p pe
  have em : e ∈ M := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_filter.mpr ⟨he,by simp [disjoint_right,n0,n3]⟩)))
  have iff : ∀ r ∈ e, r ∈ (verts C).erase (g 0) ↔ e ∈ C := fun r hr =>
    ⟨fun h => closed _ em (not_disjoint_iff.mpr ⟨r,hr,(mem_erase.mp h).2⟩),
      fun h => mem_erase.mpr ⟨fun eq => n0 (eq ▸ hr),mem_verts_of_mem h hr⟩⟩
  exact (iff t te).trans (iff p pe).symm

theorem single_contact (single : doubles N A g = ∅) (he : e ∈ O) :
    (e ∩ verts A).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht s hs
  obtain ⟨te,ta⟩ := mem_inter.mp ht
  obtain ⟨se,sa⟩ := mem_inter.mp hs
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external he te ta
  obtain ⟨j,hj,rfl⟩ := a.rim_of_external he se sa
  apply congrArg g
  by_contra ne
  have := double_trace a he hi hj ne te se
  rw [single] at this
  exact notMem_empty _ this

theorem Separation.unique (d : Separation N A g w L) (he : e ∈ O)
    {i j : ℕ} (hi : i ∈ seven) (hj : j ∈ seven) (ne : i ≠ j) (ei : g i ∈ e) : g j ∉ e := by
  intro ej
  have s : seven ⊆ verts five := by decide
  exact pair_ne a hi hj ne (card_le_one.mp (single_contact a d.single he)
    _ (mem_inter.mpr ⟨ei,a.label.vertex (s hi)⟩) _ (mem_inter.mpr ⟨ej,a.label.vertex (s hj)⟩))

theorem Separation.linear (d : Separation N A g w L) : IsL3 R := by
  have side : ∀ e ∈ O, g 1 ∈ e → ∀ f ∈ O, g 4 ∈ f → Disjoint e f := by
    intro e he ze f hf tf
    have m := d.mono e he (d.unique a he (i:=1) (j:=0) (by decide) (by decide) (by decide) ze)
      (d.unique a he (i:=1) (j:=3) (by decide) (by decide) (by decide) ze)
    have n := d.mono f hf (d.unique a hf (i:=4) (j:=0) (by decide) (by decide) (by decide) tf)
      (d.unique a hf (i:=4) (j:=3) (by decide) (by decide) (by decide) tf)
    exact disjoint_left.mpr fun t te tf' => d.out4 ((n t tf' _ tf).mp ((m _ ze t te).mp d.in1))
  have leaves : Leaves O (g 1) (g 4) :=
    ⟨a.arm_deg (by decide),a.arm_deg (by decide),side⟩
  exact leaves.linear ⟨fun _ he => a.lin.card3 _ (mem_sdiff.mp he).1,
    fun _ he _ hf => a.lin.linear _ (mem_sdiff.mp he).1 _ (mem_sdiff.mp hf).1⟩

theorem Separation.contact (d : Separation N A g w L) (he : e ∈ R) :
    (e ∩ verts A).card ≤ 1 := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  have sub : f.image (send (g 1) (g 4)) ∩ verts A ⊆ (f ∩ verts A).image (send (g 1) (g 4)) := by
    intro t ht
    obtain ⟨tf,ta⟩ := mem_inter.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp tf
    apply mem_image_of_mem
    refine mem_inter.mpr ⟨hp,?_⟩
    by_cases q : p = g 4
    · rw [q];exact a.label.vertex (by decide)
    simpa [send,q] using ta
  exact (card_le_card sub).trans (card_image_le.trans (single_contact a d.single hf))
end JSP621.Score.Five
