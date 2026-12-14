module
public import JSP621.MarkBridge

/-! When a prospective center has both pairs occupied, expand at
an ordinary intersection and the free pair. The opposite intersection
may itself be a mark. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {K O G B : System α} {g : Fin 7 → α}
  {J : Finset α → Finset α} {f : Finset α}

theorem mixed (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (bg : B ⊆ G) (cl : ClassQ (swap g B))
    (hf : f ∈ G) (hh : g 3 ∈ f) (cc : g 5 ∈ f)
    {a : Occ α} (ha : Valid (swap g B) (swap g G) a)
    (sa : 0 < score (swap g G) a.1 a.2) (no : ¬ a.1 ⊆ B) :
    score (swap g G) a.1 a.2 = 1 ∧ f ∈ a.1 := by
  have vs : Valid (swap g B) (swap g B) a := ⟨ha.1,ha.1,ha.2.2⟩
  have sub : swap g B ⊆ swap g G := union_subset_union (Subset.refl _) bg
  have eq := positions_add sub ha.1 a.2
  have sm : score (swap g G) a.1 a.2 ≤ score (swap g B) a.1 a.2 := by unfold score;omega
  have pos := sa.trans_le sm
  have ds := hd.mono_right (verts_mono bg)
  obtain ⟨one,inside⟩ := touched hg ds cl vs pos no
  refine ⟨by omega,?_⟩
  by_cases fb : f ∈ B
  · exact (touched_at hg ds cl vs pos no fb hh cc).2
  have fr : f ∉ swap g B := fun h =>
    (mem_union.mp h).elim (fun r => disjoint_left.mp (apart hd) r hf) fb
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ f, p ∈ a.2 :=
    inside.elim (fun i => ⟨_,hh,i⟩) (fun i => ⟨_,cc,i⟩)
  have inc : (⟨f,p⟩ : Position α) ∈ positions (swap g G \ swap g B) a.2 :=
    mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ hf,fr⟩,mem_inter.mpr ⟨hp,hp'⟩⟩
  have := card_pos.mpr ⟨_,inc⟩
  unfold score at sa one
  omega

theorem move (d : Markable K O) (r : Reserved (K \ O) O J)
    (hg : Function.Injective g) (hd : Disjoint (row g) (verts K)) (ht : T g ∈ K \ O)
    (he : E g ∈ O) (pair : J (T g) = {g 4,g 5}) (hf : f ∈ K) (nt : f ≠ T g)
    (hh : g 3 ∈ f) (cc : g 5 ∈ f) :
    Move K O (swap g ((K.erase (T g)).erase (E g))) (swap g (O.erase (E g))) (row g) := by
  let G := (K.erase (T g)).erase (E g)
  let B := O.erase (E g)
  have tm := (mem_sdiff.mp ht).1
  have tn := (mem_sdiff.mp ht).2
  have es := d.sub he
  have gs : G ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have bo : B ⊆ O := erase_subset _ _
  have bg : B ⊆ G := by
    intro e h
    obtain ⟨n,ho⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨n,mem_erase.mpr ⟨fun eq => tn (eq ▸ ho),d.sub ho⟩⟩
  have tv : T g ∉ G := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have ev : E g ∉ G := notMem_erase _ _
  have eq : old g G = K := by rw [old,show G = _ by rfl,
    insert_erase (mem_erase.mpr ⟨(ne hg).symm,es⟩),insert_erase tm]
  have cr : Critical (old g G) := eq.symm ▸ d.cr
  have co := connected tv (eq.symm ▸ d.co)
  have fresh := hd.mono_right (verts_mono gs)
  have hn : ∀ e ∈ G, e.Nonempty := fun e hi =>
    card_pos.mp (by rw [d.triples e (gs hi)];decide)
  have nb : ∀ e ∈ B, g 4 ∈ e → g 5 ∉ e := by
    intro e hi m n
    exact (r.2 _ ht).2.2 e (bo hi) (by rw [pair];exact insert_subset m (singleton_subset_iff.mpr n))
  have cl := closed hg (hd.mono_right (verts_mono (bo.trans d.sub))) (notMem_erase _ _)
    (by rw [insert_erase he];exact d.cl) nb
  have h3 : ∀ e ∈ swap g G, e.card ≤ 3 := fun e h => (mem_union.mp h).elim
    (fun hr => ((linear hg).card3 _ hr).le) (fun hs => (d.triples _ (gs hs)).le)
  have res : G \ B = (K \ O).erase (T g) := by
    ext e
    simp only [G,B,mem_erase,mem_sdiff]
    grind
  have sg : Disjoint ({T g,E g} : System α) G := by simp [tv,ev]
  have ce := counts hg fresh hn tv ev
  rw [eq] at ce
  have fne : f ≠ E g := fun h => (show g 5 ∉ E g by simp [E,hg.eq_iff]) (h ▸ cc)
  have fg : f ∈ G := mem_erase.mpr ⟨fne,mem_erase.mpr ⟨nt,hf⟩⟩
  have aux := @mixed α _ G B g f hg fresh bg cl fg hh cc
  refine d.move r ht bg bo (S := {T g,E g}) (R := R g)
    (by rw [insert_union,singleton_union];exact eq.symm) res sg
    (apart fresh) cl co (critical hg fresh hn tv ev cr) ?_ (grid_degree hg)
    ?_ ?_ ce ?_ ?_
  · intro e hi l hl
    have hm := mem_of_mem_erase hi
    have v := reserved_vertices r e hm
    have outside := disjoint_right.mp (hd.mono_right v)
    have len := (r.2 e hm).2.1
    have excl := (r.2 e hm).2.2 _ he
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · intro sub
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (J e).card by omega)
      exact outside hp (sub hp)
    · rw [insert_comm,pair_comm (g 3),insert_comm]
      exact avoiding_pair len (fun h => outside h (by simp [row])) (fun h => excl
        (by rw [h];simp [E,insert_subset_iff]))
    · rw [insert_comm,pair_comm (g 4),insert_comm]
      apply avoiding_pair len (fun h => outside h (by simp [row]))
      exact fun h => (mem_erase.mp hi).1 (r.1 hm ht (by rw [h,pair,pair_comm]))
    rw [insert_comm,pair_comm (g 3),insert_comm]
    exact avoiding_pair len (fun h => outside h (by simp [row])) (fun h => excl
      (by rw [h];simp [E,insert_subset_iff]))
  · rw [support]
    exact union_subset_union (Subset.refl _) (union_subset
      (fun _ h => mem_verts_of_mem tm h) (fun _ h => mem_verts_of_mem es h))
  · intro F fo y yf dy lim
    have out : y ∉ T g := by
      intro hy
      have bad := card_le_one.mp (show (K.filter (y ∈ ·)).card ≤ 1 from dy.le)
        _ (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hy⟩) _ (mem_filter.mpr ⟨d.sub fo,yf⟩)
      exact (mem_sdiff.mp ht).2 (bad.symm ▸ fo)
    have nr := disjoint_right.mp hd (mem_verts_of_mem (d.sub fo) yf)
    have fne : F ≠ E g := by
      intro same
      rw [same] at lim
      have sub : ({g 3,g 4} : Finset α) ⊆ T g ∩ E g := by
        simp [insert_subset_iff,T,E]
      have n := card_le_card sub
      rw [card_pair (hg.ne (by decide))] at n
      omega
    have no : y ∉ E g := by
      intro hy
      exact fne (card_le_one.mp (show (K.filter (y ∈ ·)).card ≤ 1 from dy.le)
        _ (mem_filter.mpr ⟨d.sub fo,yf⟩) _ (mem_filter.mpr ⟨es,hy⟩))
    refine ⟨mem_erase.mpr ⟨fne,fo⟩,?_⟩
    rw [support]
    exact fun h => (mem_union.mp h).elim nr (fun m => (mem_union.mp m).elim out no)
  · intro a va sa ta b vb sb tb dis
    exact disjoint_left.mp (va.disjoint_base vb dis h3) (aux va sa ta).2 (aux vb sb tb).2
  intro a va sa ta
  have := (aux va (sa.symm ▸ (by decide : 0 < (2:ℕ))) ta).1
  exact absurd (this.symm.trans sa) (by decide)
end JSP621.Hinge
