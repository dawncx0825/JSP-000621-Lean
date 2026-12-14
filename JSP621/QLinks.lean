module
public import JSP621.QCharge
public import JSP621.QSingle

/-! External links survive the fold and charge deleted triples. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H C K : System α} {g : ℕ → α}
  {W T : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)
variable (d : QFold N A g W z)
include d

theorem preserve_links (s : C ⊆ R) :
    (links R C).image (image p) ⊆ links M C := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨hr,no⟩ := mem_sdiff.mp he
  obtain ⟨xe,xc⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ hr,
    fun eq => no (d.old hr (s eq) ▸ eq)⟩,x,mem_inter.mpr ⟨?_,xc⟩⟩
  have nx : x ∉ W := by
    intro xw
    obtain ⟨r,hr',xr⟩ := in_verts_iff.mp xc
    exact no (d.unique (s hr') xr (d.wv xw) e hr xe ▸ hr')
  exact mem_image.mpr ⟨x,xe,ite_eq_right nx⟩

theorem link_bound (s : C ⊆ R) :
    (links R C).card ≤ (links M C).card := by
  have inj := d.map_inj.mono (show ↑(links R C) ⊆ (↑R : Set (Finset α)) from
    fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card (d.preserve_links s))

omit d in
theorem side_links (out : Disjoint (verts C) V) :
    links N C ⊆ links R C := by
  intro e he
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨en,no⟩ := mem_sdiff.mp he
  obtain ⟨xe,xc⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨en,
    fun ea => disjoint_left.mp out xc (mem_verts_of_mem ea xe)⟩,no⟩,x,hx⟩

theorem strict_links (cr : Critical N) (co : Connected N) (s : K ⊆ M)
    {P : Finset (System α)} (u : P ⊆ comps K)
    (out : ∀ C ∈ P, Disjoint (verts C) V)
    (c : System α → ℕ) (sl : ∀ C ∈ P, Slots N C (c C)) :
    ∑ C ∈ P, c C ≤ (M \ K).card - 1 := by
  have sub : ∀ C ∈ P, C ⊆ M := fun _ hc => (isClosedIn_of_mem_comps (u hc)).1.trans s
  have r : ∀ C ∈ P, C ⊆ R := fun _ hc => d.ordinary (sub _ hc)
    (fun h => disjoint_left.mp (out _ hc) h (d.wv d.zw))
  rcases P.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [d.lin.card3 _ he]; decide)
  have strict := strict_matching co hn cr P c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (u hc),lt_of_le_of_lt (r _ hc) d.strict⟩)
    (fun _ a _ b => disjoint_verts_of_comps (u a) (u b))
    (fun _ hc => (sl _ hc).capacity)
  have sb : P.biUnion (links N) ⊆ R := by
    intro e he
    obtain ⟨C,hc,he⟩ := mem_biUnion.mp he
    exact (mem_sdiff.mp (mem_filter.mp (side_links (out C hc) he)).1).1
  have cut : (P.biUnion (links N)).image (image p) ⊆ M \ K := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨C,hc,he⟩ := mem_biUnion.mp he
    exact surviving_links M K (mem_biUnion.mpr ⟨C,u hc,d.preserve_links (r _ hc)
      (mem_image_of_mem _ (side_links (out C hc) he))⟩)
  have le := card_le_card cut
  rw [card_image_of_injOn (d.map_inj.mono (show ↑(P.biUnion (links N)) ⊆
    (↑R : Set (Finset α)) from fun _ h => sb h))] at le
  omega

theorem arms_count (s : K ⊆ M) (hc : C ∈ comps K) (no : z ∉ verts C)
    (pos : 0 < (verts C ∩ V).card) :
    4 ≤ (incidences M C).card + 2 * (verts C ∩ V).card ∧
    ((M \ K).card < 2 → 2 ≤ (verts C ∩ V).card) ∧
    ((M \ K).card = 0 → 3 ≤ (verts C ∩ V).card) := by
  have l := (isClosedIn_of_mem_comps hc).1.trans s
  have r := d.ordinary l no
  have sub : links M C ⊆ M \ K := fun _ he =>
    surviving_links M K (mem_biUnion.mpr ⟨C,hc,he⟩)
  have le := d.link_bound r
  have mj := card_le_card sub
  have one : (verts C ∩ V).card = 1 → 2 ≤ (links R C).card := by
    intro eq
    obtain ⟨x,hx⟩ := card_eq_one.mp eq
    obtain ⟨xc,xv⟩ := mem_inter.mp (show x ∈ verts C ∩ V by rw [hx]; simp)
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp xc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (d.arm_point xv (r he) xe)
    refine (d.two_links r hi hx).trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha,x,xh⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,x,inter_subset_inter (Subset.refl _) sdiff_subset xh⟩
  have := links_le_positions M C
  refine ⟨by omega,by omega,?_⟩
  intro zero
  apply d.isolated r (nonempty_of_mem_comps hc)
  refine disjoint_left.mpr ?_
  intro x xc xr
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xr
  have : 0 < (links R C).card := card_pos.mpr
    ⟨e,mem_filter.mpr ⟨he,x,mem_inter.mpr ⟨xe,xc⟩⟩⟩
  omega

end QFold
end JSP621.Score
