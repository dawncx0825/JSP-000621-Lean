module
public import JSP621.SharedFrame
public import JSP621.SharedArms
public import JSP621.SharedDelete

/-! Opposite-row geometry used in the two fold tests. The two
surviving even ports are joined by a common terminal or a connected
exterior family. The first even pair lies on a tight exterior family
or each of its points has another high edge. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction FiveFrame Merge
open Five (top bot fold special absent Held pair)
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
  {i j : ℕ} {w x : α} {e : Finset α}

def Joined (N A : System α) (g : ℕ → α) : Prop :=
  ∀ L : Finset α, (∀ e ∈ del N (verts A), ∀ x ∈ e, x ∈ L → e ⊆ L) →
    ∀ i ∈ ({0,2} : Finset ℕ), offPair N A g i ⊆ L → (offPair N A g 4 ∩ L).Nonempty

def Safe (N A : System α) (g : ℕ → α) : Prop :=
  ∀ x ∈ offPair N A g 0, 3 ≤ deg N x ∧
    ((∃ J ⊆ del N (verts A), x ∈ verts J ∧ 2 ≤ J.card ∧ (verts J).card = J.card + 2) ∨
      ∃ e ∈ N \ A, x ∈ e ∧ g 0 ∉ e ∧ g 3 ∉ e ∧ Disjoint e (top g) ∧
        ∀ y ∈ e, y ≠ g 4 → 3 ≤ deg N y)

local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "M" => Five.model N A g
local notation "R" => merged (N \ A) (g 0) (g 3)
variable (a : SharedFrame N A g)
include a

theorem old_edge (he : e ∈ B) : e ∈ N \ A := by
  obtain ⟨en,dis⟩ := mem_filter.mp he
  obtain ⟨x,xe⟩ := card_pos.mp (show 0 < e.card by rw [a.lin.card3 _ en];decide)
  exact mem_sdiff.mpr ⟨en,fun ea => disjoint_left.mp dis xe (mem_verts_of_mem ea xe)⟩

theorem fixed (xa : x ∉ verts A) : fold g x = x :=
  ite_eq_right fun eq : x = g 3 => xa (eq.symm ▸ a.label.vertex (by decide))

theorem raw (he : e ∈ B) : e ∈ R := mem_image.mpr ⟨e,a.old_edge he,
  (image_congr (fun _ hx => a.fixed (disjoint_left.mp (mem_filter.mp he).2 hx))).trans image_id⟩

theorem fold_arm (hi : i ∈ rim) :
    insert (fold g (g i)) (P i) ∈ R := by
  obtain ⟨_,dis,arm⟩ := a.single hi
  refine mem_image.mpr ⟨_,arm,?_⟩
  change (insert (g i) (P i)).image (fold g) = _
  rw [image_insert,(image_congr (show ∀ y ∈ P i, fold g y = id y from fun _ h =>
    a.fixed (disjoint_left.mp dis h))).trans image_id]

theorem pair_joined (q : Joined N A g) (hc : C ∈ comps (pair N A g w)) (tc : top g ∈ C) :
    bot g ∈ C := by
  have cl := isClosedIn_of_mem_comps hc
  have rest : ∀ e ∈ N \ A, g 0 ∉ e → g 3 ∉ e → e ∈ pair N A g w := by
    intro e he hn hm
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨he,disjoint_insert_right.mpr ⟨hn,disjoint_singleton_right.mpr hm⟩⟩)))
  have old : ∀ e ∈ B, e ∈ pair N A g w := by
    intro e he
    apply rest _ (a.old_edge he)
    all_goals exact disjoint_right.mp (mem_filter.mp he).2 (a.point (by decide)).1
  have arm (k : ℕ) (hk : k ∈ ({2,4} : Finset ℕ)) :
      insert (g k) (P k) ∈ pair N A g w := by
    obtain ⟨_,dis,ed⟩ := a.single ((show ({2,4} : Finset ℕ) ⊆ rim by decide) hk)
    have neq := (show ∀ k ∈ ({2,4} : Finset ℕ), 0 ≠ k ∧ 3 ≠ k by decide) k hk
    have kv := (show ({2,4} : Finset ℕ) ⊆ seven by decide) hk
    exact rest _ ed (fun h => (mem_insert.mp h).elim (a.pair_ne (by decide) kv neq.1)
      (disjoint_right.mp dis (a.point (by decide)).1))
      (fun h => (mem_insert.mp h).elim (a.pair_ne (by decide) kv neq.2)
        (disjoint_right.mp dis (a.point (by decide)).1))
  have ac := cl.2 _ (arm 2 (by decide)) (not_disjoint_iff.mpr
    ⟨g 2,mem_insert_self _ _,mem_verts_of_mem tc (by simp [top])⟩)
  obtain ⟨y,hy⟩ := q (verts C) (fun _ he y ye yc _ h => mem_verts_of_mem
    (cl.2 _ (old _ he) (not_disjoint_iff.mpr ⟨y,ye,yc⟩)) h) 2 (by decide)
      (fun _ h => mem_verts_of_mem ac (mem_insert_of_mem h))
  have bc := cl.2 _ (arm 4 (by decide)) (not_disjoint_iff.mpr
    ⟨y,mem_insert_of_mem (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩)
  exact cl.2 _ (mem_insert_of_mem (mem_insert_self _ _)) (not_disjoint_iff.mpr
    ⟨g 4,by simp [bot],mem_verts_of_mem bc (mem_insert_self _ _)⟩)

theorem model_count (q : Joined N A g) (held : Held R K) (bk : bot g ∈ K) :
    (special g K).card ≤ 1 + absent K (top g) := by
  have step : ∀ C ∈ comps K, ∀ i ∈ ({0,2} : Finset ℕ), g i ∈ verts C → bot g ∈ C := by
    intro C hc i hi iv
    have ir := (show ({0,2} : Finset ℕ) ⊆ rim by decide) hi
    have fix : fold g (g i) = g i := ite_eq_right (a.pair_ne (j:=3)
      ((show rim ⊆ seven by decide) ir) (by decide)
      (fun eq => (by decide : 3 ∉ ({0,2} : Finset ℕ)) (eq ▸ hi)))
    have sub := held.place hc (a.fold_arm ir) (mem_insert_self _ _) (by rwa [fix])
    obtain ⟨y,hy⟩ := q (verts C) (fun _ he _ ye yc => held.place hc (a.raw he) ye yc)
      _ hi (fun _ h => sub (mem_insert_of_mem h))
    have other := held.place hc (a.fold_arm (by decide : 4 ∈ rim))
      (mem_insert_of_mem (mem_inter.mp hy).1) (mem_inter.mp hy).2
    have at4 : g 4 ∈ verts C := other (mem_insert.mpr (Or.inl
      (show fold g (g 4) = g 4 from ite_eq_right (a.pair_ne (by decide) (by decide) (by decide))).symm))
    exact (isClosedIn_of_mem_comps hc).2 _ bk (not_disjoint_iff.mpr ⟨g 4,by simp [bot],at4⟩)
  have main : ∀ C ∈ special g K, bot g ∉ C → g 1 ∈ verts C ∧ top g ∉ K := by
    intro C hc no
    obtain ⟨hc,x,hx⟩ := mem_filter.mp hc
    obtain ⟨xc,xx⟩ := mem_inter.mp hx
    have eq := (mem_union.mp xx).resolve_right fun hb =>
      no ((isClosedIn_of_mem_comps hc).2 _ bk (not_disjoint_iff.mpr ⟨x,hb,xc⟩))
    have nt : top g ∉ K := fun h => no (step C hc 0 (by decide) (mem_verts_of_mem
      ((isClosedIn_of_mem_comps hc).2 _ h (not_disjoint_iff.mpr ⟨x,eq,xc⟩)) (mem_insert_self _ _)))
    refine ⟨?_,nt⟩
    simp only [top,mem_insert,mem_singleton] at eq
    rcases eq with rfl|rfl|rfl
    · exact (no (step _ hc _ (by decide) xc)).elim
    · exact xc
    exact (no (step _ hc _ (by decide) xc)).elim
  have base := Five.row_single bk (insert_nonempty _ _)
  unfold absent
  split
  next tk =>
    apply (card_le_card (show special g K ⊆ Five.hits K (bot g) from ?_)).trans base
    intro C hc
    have bc := by_contra fun n => (main _ hc n).2 tk
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,_,mem_inter.mpr
      ⟨mem_verts_of_mem bc (mem_insert_self _ _),mem_insert_self _ _⟩⟩
  have low : ((comps K).filter (fun C => g 1 ∈ verts C)).card ≤ 1 := by
    apply card_le_one.mpr
    intro C hc D hd
    by_contra ne
    exact disjoint_left.mp (disjoint_verts_of_comps (mem_filter.mp hc).1
      (mem_filter.mp hd).1 ne) (mem_filter.mp hc).2 (mem_filter.mp hd).2
  apply (card_le_card (show special g K ⊆ Five.hits K (bot g) ∪
    (comps K).filter (fun C => g 1 ∈ verts C) from ?_)).trans
    ((card_union_le _ _).trans (Nat.add_le_add base low))
  intro C hc
  by_cases bc : bot g ∈ C
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hc).1,_,mem_inter.mpr
      ⟨mem_verts_of_mem bc (mem_insert_self _ _),mem_insert_self _ _⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hc).1,(main _ hc bc).1⟩)
end JSP621.Score.SharedFrame
