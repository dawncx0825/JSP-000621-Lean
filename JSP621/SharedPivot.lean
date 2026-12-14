module
public import JSP621.SharedSingle

/-! The marked component at the common row. If its numerical estimate
fails, every choice of centre yields an intact block using the row,
with that centre inside and another point of the row outside. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Packing Score
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {H G : System α}
local notation "L" => swap g G
local notation "K" => old g G
local notation "D" => ({g 0,g 3,g 4} : Finset α)
local notation "E" => ({g 1,g 3,g 5} : Finset α)

theorem shared (first : FirstQ H) (hg : Function.Injective g) (hd : Disjoint (row g) (verts K))
    (nt : T g ∉ G) (hc : ClassQ G) (cr : Critical K) (co : Connected K)
    (lin : ∀ e ∈ G, (e ∩ T g).card ≤ 1)
    (sm : size K + 5 < size H) (bad : ¬ SharedSpecial K (T g)) : Witness K (T g) (g 3) := by
  have gs : G ⊆ K := subset_insert _ _
  have fresh := hd.mono_right (verts_mono gs)
  have old : ∀ y ∈ T g, g 3 ≠ y → ∀ e ∈ G, g 3 ∈ e → y ∉ e := by
    intro y yt zy e he ze ye
    exact zy (card_le_one.mp (lin _ he) _ (mem_inter.mpr ⟨ze,by simp [T]⟩)
      _ (mem_inter.mpr ⟨ye,yt⟩))
  have cl := closed hg fresh hc (old (g 4) (by simp [T]) (hg.ne (by decide)))
    (old (g 5) (by simp [T]) (hg.ne (by decide)))
  have hn := hc.1.edges_nonempty
  have cc := critical hg fresh hn nt cr
  have lc := connected nt co
  have ⟨sz,val⟩ := counts hg fresh hn nt cr
  have h3 : ∀ e ∈ L, e.card ≤ 3 := fun _ h => (cl.1.1.card3 _ h).le
  obtain ⟨P,hp⟩ := exists_maximizing L L
  obtain ⟨alt,tie⟩ := first.smaller L cl (sz.trans_lt sm) L (Subset.refl _) cc lc P hp
  have bound := alt.resolve_right fun a => neLeaf hg fresh hn nt cr a.2.2
  by_cases ok : ∀ a ∈ P, a.1 ⊆ G
  · exfalso
    apply bad
    left
    have le : amount L P ≤ amount K P := sum_le_sum fun _ h => column_old hg fresh nt (ok _ h)
    refine ⟨P,?_,by unfold excess at bound;unfold gap excess;omega,?_⟩
    · rw [Crown.old,erase_insert nt]
      exact ⟨fun a h => ⟨ok a h,(ok a h).trans gs,(hp.1.1 a h).2.2⟩,hp.1.2⟩
    intro eq a ha
    have same := tie (by unfold gap excess at eq;unfold excess at bound ⊢;omega) a ha
    have inc := column_old hg fresh nt (ok a ha)
    unfold score at same inc ⊢
    omega
  push Not at ok
  obtain ⟨a,ha,touch⟩ := ok
  have va := hp.1.1 a ha
  have pos := hp.2.1 a ha
  have zi := touched hg fresh h3 va touch
  obtain ⟨sub,n₀,n₁⟩ := restrict_block hg fresh va
  have pf : g 0 ∉ verts G := disjoint_left.mp fresh (by simp [row])
  have qf : g 1 ∉ verts G := disjoint_left.mp fresh (by simp [row])
  have gm : G ⊆ L := subset_union_right
  have dm : D ∈ L := mem_union_left _ (by rw [layout];simp)
  have em : E ∈ L := mem_union_left _ (by rw [layout];simp)
  have te : T g = {g 3,g 4,g 5} := by simp [T]
  have tr : T g = {g 3,g 5,g 4} := by rw [te];ext;simp;tauto
  by_cases da : D ∈ a.1
  · by_cases ea : E ∈ a.1
    · exact (bad (both hg fresh nt (cr.cutFree (by
        intro e he
        rcases mem_insert.mp he with rfl|he
        · exact card_pos.mp (by rw [cardT hg];decide)
        exact hn _ he) co) h3 va pos da ea)).elim
    have sa : a.1 ⊆ insert D G := by
      intro e he
      exact mem_insert.mpr ((mem_insert.mp (sub he)).imp_right fun h =>
        (mem_insert.mp h).resolve_left (fun (eq : e = E) => ea (eq ▸ he)))
    rw [Crown.old,te]
    exact single gm em pf qf (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
      va pos sa da ea n₀ zi (by rwa [te] at lin)
  have sa : a.1 ⊆ insert E G := fun _ he => (mem_insert.mp (sub he)).resolve_left
    (fun eq => da (eq ▸ he))
  have ea : E ∈ a.1 := by
    by_contra no
    exact touch fun _ he => (mem_insert.mp (sa he)).resolve_left (fun eq => no (eq ▸ he))
  rw [Crown.old,tr]
  exact single gm dm qf pf (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
    va pos sa ea da n₁ zi (by rwa [tr] at lin)

end JSP621.Crown
