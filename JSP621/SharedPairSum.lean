module
public import JSP621.SharedPairFee
public import JSP621.SharedPath

/-! For the common-point replacement only the even port must admit deletion. The two surviving rows are joined by the opposite side. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction
open JSP621.Merge hiding model
open Five (top bot pair pairR low_row pair_to_del fee fee_sum total_fee special row_tight no_pendant)
section
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α} {w u v : α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)
variable (a : SharedFrame N A g)
include a
theorem pair_side_proper (cd : C ⊆ D) : C ⊂ J := by
  have ba : bot g ∈ A := by
    simpa only [bot,image_insert,image_singleton] using a.label.edge (show {6,4,5} ∈ five by decide)
  have bj : bot g ∈ J := mem_del_of_not_mem (a.sub ba) (by
    have x : g 0 ≠ g 6 := pair_ne a (by decide) (by decide) (by decide)
    have y : g 0 ≠ g 4 := pair_ne a (by decide) (by decide) (by decide)
    have z : g 0 ≠ g 5 := pair_ne a (by decide) (by decide) (by decide)
    simp [bot,x,y,z])
  exact ⟨cd.trans pair_to_del,fun h => (mem_sdiff.mp (mem_filter.mp (cd (h bj))).1).2 ba⟩

theorem pair_side_bound (del0 : ClassQ J ∧ Critical J ∧ Connected J) (hl : {g 3,w,v} ∈ N \ A) (hk : K ⊆ M)
    (P : Finset (System α)) (cp : P ⊆ comps K)
    (no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty)
    (c : System α → ℕ) (slots : ∀ C ∈ P, Slots J C (c C)) :
    (∑ C ∈ P, c C) ≤ (R \ K).card := by
  rcases P.eq_empty_or_nonempty with pe|ne
  · rw [pe,sum_empty]
    exact Nat.zero_le _
  obtain ⟨cl,cr,co⟩ := del0
  have side : ∀ C ∈ P, C ⊆ D ∧ Disjoint (verts C) (verts A) := fun _ hc =>
    pair_side a ((isClosedIn_of_mem_comps (cp hc)).1.trans hk) (no _ hc)
  have strict := strict_matching co cl.1.edges_nonempty cr _ c ne
    (fun _ hc => ⟨nonempty_of_mem_comps (cp hc),pair_side_proper a (side _ hc).1⟩)
    (fun _ hc _ hb => disjoint_verts_of_comps (cp hc) (cp hb))
    (fun _ hc => (slots _ hc).capacity)
  have sub : P.biUnion (links J) ⊆ insert {g 3,w,v} (R \ K) := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    obtain ⟨en,nk⟩ := mem_sdiff.mp (surviving_links J K (mem_biUnion.mpr ⟨C,cp hc,ec⟩))
    obtain ⟨en,avoid⟩ := mem_filter.mp en
    obtain ⟨z,hz⟩ := (mem_filter.mp ec).2
    obtain ⟨ze,zc⟩ := mem_inter.mp hz
    have na : e ∈ N \ A := mem_sdiff.mpr ⟨en,fun ea =>
      disjoint_left.mp (side _ hc).2 zc (mem_verts_of_mem ea ze)⟩
    by_cases three : g 3 ∈ e
    · exact mem_insert.mpr (Or.inl ((a.arm (i:=3) (by decide)).unique ⟨na,three⟩ ⟨hl,by simp⟩))
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_of_mem
      (mem_filter.mpr ⟨na,disjoint_right.mpr ?_⟩),nk⟩)
    intro x hx xe
    rcases mem_insert.mp hx with rfl|eq
    · exact disjoint_left.mp avoid xe (mem_singleton_self _)
    exact three (mem_singleton.mp eq ▸ xe)
  exact Nat.le_of_lt_succ (strict.trans_le ((card_le_card sub).trans (card_insert_le _ _)))

theorem pair_aggregate (del0 : ClassQ J ∧ Critical J ∧ Connected J) (first : FirstQ H) (sz : size N ≤ size H)
    (hw : w ∉ verts A) (hu : u ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (rob : Robust J) (hk : K ⊆ M) (ck : Critical K) :
    6 * value unitCost K ≤ 6 * ((special g K).card : ℤ) + 2 + 9 * ((R \ K).card : ℤ) := by
  have kn := (cl.1.mono hk).edges_nonempty
  obtain ⟨cj,cr,co⟩ := del0
  have sj := (size_sub (show J ⊆ N from del_subset _ _)).trans sz
  let P := comps K \ special g K
  have sp : special g K ⊆ comps K := filter_subset _ _
  have cp : P ⊆ comps K := sdiff_subset
  have no : ∀ C ∈ P, ¬ (verts C ∩ (top g ∪ bot g)).Nonempty :=
    fun _ h p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨cp h,p⟩)
  have piece : ∀ C ∈ comps K, ∃ k : ℕ, (C ∈ P → Slots J C k) ∧
      (C ∈ special g K → k = 2) ∧
      6 * value unitCost C ≤ 2 * (fee R K v (verts C) : ℤ) + 3 * k := by
    intro C hc
    by_cases sc : C ∈ special g K
    · refine ⟨2,fun h => ((mem_sdiff.mp h).2 sc).elim,fun _ => rfl,?_⟩
      have := pair_special a first sz hw hu hf hl cl rob hk ck hc (mem_filter.mp sc).2
      omega
    have cs := (isClosedIn_of_mem_comps hc).1.trans hk
    obtain ⟨cd,dis⟩ := pair_side a cs (no C (mem_sdiff.mpr ⟨hc,sc⟩))
    obtain ⟨k,_,slots,le⟩ := exterior_charge first cj.1.1 cr co rob sj
      (cl.sub cs) (pair_side_proper a cd) (ck.component kn hc) (component_connected kn hc)
    refine ⟨k,fun _ => slots,fun h => (sc h).elim,?_⟩
    have pos := fee_transfer hl a hw hc dis (Subset.refl _) (Subset.refl _) cd
    have z : (positions (C \ C) (verts C)).card = 0 := by simp [positions]
    unfold incidences at le
    omega
  choose! c data using piece
  have side := pair_side_bound a ⟨cj,cr,co⟩ hl hk P cp no c (fun _ hc => (data _ (cp hc)).1 hc)
  have total : (∑ C ∈ P, c C) + (special g K).card * 2 = ∑ C ∈ comps K, c C := by
    have eq : (∑ C ∈ special g K, c C) = (special g K).card * 2 := by
      rw [sum_congr rfl (show ∀ C ∈ special g K, c C = 2 from fun C hc =>
        (data _ (sp hc)).2.1 hc),sum_const,smul_eq_mul]
    rw [← eq]
    exact sum_sdiff sp
  have agg := sum_le_sum (s := comps K) (fun _ hc => (data _ hc).2.2)
  simp only [sum_add_distrib,← mul_sum,value_sum unitCost kn,← Nat.cast_sum] at agg
  have cap := total_fee (K := K) (v := v) cl
  have ceil : (∑ C ∈ comps K, c C) ≤ (R \ K).card + (special g K).card * 2 :=
    total.ge.trans (Nat.add_le_add_right side _)
  omega
end

section
variable {α : Type*} [DecidableEq α] {H N A K : System α} {g : ℕ → α}
  {w u v : α} {e q : Finset α}
local notation "D" => del (N \ A) (insert (g 0) (Singleton.singleton (g 3) : Finset α))
local notation "Q" => insert (g 3) (insert (g 0) (Singleton.singleton w : Finset α))
local notation "M" => pair N A g w
local notation "R" => pairR N A g w
local notation "J" => del N (Singleton.singleton (g 0) : Finset α)
variable (a : SharedFrame N A g)
include a

theorem pair_common_live (safe : Safe N A g) (hw : w ∉ verts A)
    (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A) : w ∈ verts D := by
  have high := (safe w (by
    have h := a.external (by decide : 0 ∈ rim) hf (by simp)
    have m : w ∈ insert (g 0) (FiveFrame.offPair N A g 0) := by rw [← h];simp
    exact (mem_insert.mp m).resolve_left (fun e => hw (e.symm ▸ a.label.vertex (by decide))))).1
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

theorem pair_top (safe : Safe N A g) (hw : w ∉ verts A) (hf : {g 0,w,u} ∈ N \ A) (hl : {g 3,w,v} ∈ N \ A)
    (cl : ClassQ M) (hk : K ⊆ M) (ck : Critical K) (rk : R ⊆ K) : top g ∈ K := by
  by_contra nt
  obtain ⟨e,ed,we⟩ := in_verts_iff.mp (pair_common_live a safe hw hf hl)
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
end

open FiveFrame
variable {α : Type*} [DecidableEq α] {H N A : System α} {g : ℕ → α}

theorem apart (a : SharedFrame N A g) (first : FirstQ H) (sz : size N ≤ size H)
    (val : value unitCost N = 3) (q : Joined N A g) (safe : Safe N A g)
    (del0 : ClassQ (del N {g 0}) ∧ Critical (del N {g 0}) ∧ Connected (del N {g 0}))
    (rob : Robust (del N {g 0})) : Disjoint (offPair N A g 0) (offPair N A g 3) := by
  apply disjoint_left.mpr
  intro w w0 w3
  have hw := (mem_sdiff.mp w0).2
  have edge (i : ℕ) (hi : i ∈ rim) (wi : w ∈ offPair N A g i) :
      ∃ u ∉ verts A, {g i,w,u} ∈ N \ A := by
    obtain ⟨n,dis,arm⟩ := a.single hi
    obtain ⟨u,eq⟩ := card_eq_one.mp (show ((offPair N A g i).erase w).card = 1 by
      rw [card_erase_of_mem wi,n])
    have ui := mem_of_mem_erase (show u ∈ (offPair N A g i).erase w by rw [eq];simp)
    exact ⟨u,disjoint_left.mp dis ui,by rw [←eq,insert_erase wi];exact arm⟩
  obtain ⟨u,hu,hf⟩ := edge 0 (by decide) w0
  obtain ⟨v,_,hl⟩ := edge 3 (by decide) w3
  have cl := a.pair_class del0.1 hw (by
    intro e he h1 h2
    rw [a.external (by decide : 1 ∈ rim) he h1] at h2
    exact (mem_insert.mp h2).elim (a.pair_ne (by decide) (by decide) (by decide))
      (fun h => (mem_sdiff.mp h).2 (a.label.vertex (by decide))))
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  obtain ⟨tr,br,miss⟩ := a.pair_rows hw hk
  have lo := a.pair_budget hw hu hf hl val cl
  have hi := a.pair_aggregate del0 first sz hw hu hf hl cl rob hk ck
  obtain ⟨rk,_,_,tie⟩ := row_tight tr br miss hk tk lo
    (by split <;> omega)
  obtain ⟨eq,n⟩ := tie (a.pair_top safe hw hf hl cl hk ck rk)
  subst K
  obtain ⟨C,hc,tc⟩ := mem_biUnion.mp (show top g ∈ (comps (pair N A g w)).biUnion id by
    rw [biUnion_comps cl.1.edges_nonempty];exact mem_insert_self _ _)
  exact Five.special_separate n C hc tc (a.pair_joined q hc tc)

end JSP621.Score.SharedFrame
