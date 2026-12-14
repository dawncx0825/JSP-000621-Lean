module
public import JSP621.LeafSaturation
public import JSP621.LeafRetain
public import JSP621.Twin

/-!
Collapse the leaf substitution to a single critical component in the
absence of an excess-one pair obstruction on any side. The full one-unit
bonus per side is used only here, after reserving the enabling end.
-/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H K C : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ}

theorem side_bonus (h : FirstQ H) (hz : Blank H)
    (hkn : ∀ e ∈ K, e.Nonempty) (hck : Critical K) (hC : C ∈ comps K)
    (hc : C ⊆ del H (inside g)) (hn : (inside g).Nonempty) (hs : inside g ⊆ verts H)
    (ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing H C Q ∧
      (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd)) :
    ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C + 1 ≤ (c : ℤ) + (share H K g C).card := by
  have hsub : C ⊂ H := lt_of_le_of_lt hc (del_ssubset hs hn)
  have hcc := hck.component hkn hC
  have hconn := component_connected hkn hC
  obtain ⟨Q,hq,hdef⟩ := ip C hsub hcc hconn
  obtain ⟨c,hslots,hle⟩ := twin_piece unitCost (fun _ _ => le_rfl) h.co h.cl.1.edges_nonempty
    h.cr (fun _ he => (h.cl.1.1.card3 _ he).le) h.ih hsub hcc hconn hq hdef
  have hh : Family H H Q := ⟨fun a ha => (hq.1.1 a ha).mono hsub.1,hq.1.2⟩
  rw [hz Q hh] at hle
  have hv : verts C ⊆ verts H \ inside g := fun _ hx =>
    mem_sdiff.mpr ⟨verts_mono hsub.1 hx,disjoint_left.mp (disjoint_verts_del H _) (verts_mono hc hx)⟩
  have hp : incidences H C ⊆ share H K g C := by
    unfold share
    rw [inter_eq_left.mpr hv]
    exact component_positions hC
  have := card_le_card hp
  exact ⟨c,hslots,by omega⟩

theorem only_component (h : FirstQ H) (hz : Blank H) (hi : 2 ≤ value unitCost H)
    (ar : TwoArms H k g f l i j) (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4)
    (ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing H C Q ∧
      (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd)) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, tau K = tau M → Critical K → ∀ S ∈ comps K, {t,g i,g j} ∈ S →
      Core unitCost M S → S = M := by
  intro M K hk tk ck S hs ht core
  have hn := d.edges_nonempty (h.cl.1.mono (del_subset H _)).edges_nonempty
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  have hsp : 2 * value unitCost S ≤ 2 + ((share H K g S).card : ℤ) := by
    obtain ⟨P,hp⟩ := exists_maximizing M S
    have := special_score ar hb d hz hk hs hp.1
    have he := (core P hp).1.resolve_right fun h' =>
      d.incompatible ((isClosedIn_of_mem_comps hs).1.trans hk) ht h'.2.2
    unfold excess at he
    omega
  have hside := fun C (hC : C ∈ (comps K).erase S) => side_subset ar hk hs ht hC
  have aux := fun C hC => side_bonus h hz hkn ck (mem_of_mem_erase hC) (hside C hC)
    ⟨g i,mem_image_of_mem _ ar.pos⟩ (interior_support hb) ip
  choose! c hc using aux
  have hslt := reserve_end ar hb hg h.co h.cl.1.edges_nonempty h.cr hd.ge (erase_subset S _)
    hside c (fun _ hC => (hc _ hC).1.capacity)
  have hsum := sum_le_sum (s := (comps K).erase S) (fun C hC => (hc C hC).2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,← Nat.cast_sum] at hsum
  have hslots : (∑ C ∈ (comps K).erase S, c C) ≤ ((H \ edges k g) \ K).card := hslt
  clear hslt
  have hv := sum_erase_add (comps K) (value unitCost) hs
  rw [value_sum _ hkn] at hv
  have hbnd := sum_erase_add (comps K) (fun C => (share H K g C).card) hs
  have htot := total_share h.cl.1 K k hg
  have hp : value unitCost H ≤ value unitCost M := potential ar hg hb h.cl.1.edges_nonempty hd d
  have hsub : H \ edges k g ⊆ M := by
    rw [← delete_base ar hb]
    exact subset_insert _ _
  have hj : ((H \ edges k g) \ K).card ≤ (M \ K).card :=
    card_le_card (sdiff_subset_sdiff hsub (Subset.refl _))
  have gain : value unitCost H + 2 * ((M \ K).card : ℤ) ≤ value unitCost K := by
    have := card_sdiff_add_card_eq_card hk
    have := card_le_card (verts_mono hk)
    rw [ordinary_value,ordinary_value] at hp
    rw [ordinary_value,ordinary_value]
    omega
  have he : (comps K).erase S = ∅ := card_eq_zero.mp (by omega)
  simp only [he,sum_empty,card_empty] at hsum hv hbnd
  have hm : M \ K = ∅ := card_eq_zero.mp (by omega)
  have hmk := Subset.antisymm hk (sdiff_eq_empty_iff_subset.mp hm)
  have hsingle : comps K = {S} := by
    rw [← insert_erase hs,he]
    rfl
  have heq := biUnion_comps hkn
  rw [hsingle,singleton_biUnion] at heq
  exact heq.trans hmk

theorem collapse (h : FirstQ H) (hz : Blank H) (hi : 2 ≤ value unitCost H)
    (ar : TwoArms H k g f l i j) (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4)
    (ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing H C Q ∧
      (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd)) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    Critical M ∧ Connected M ∧ Core unitCost M M := by
  intro M
  obtain ⟨cl,sm⟩ := swap_closed ar hg hb h.cl d
  have mlt : size M < size H := by unfold M; omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have hkn := (cl.1.mono hk).edges_nonempty
  have ht := retain h hz hi ar hg hb d hd K hk tk ck
  obtain ⟨S,hs,hs'⟩ := mem_biUnion.mp (show {t,g i,g j} ∈ (comps K).biUnion id by
    rw [biUnion_comps hkn]
    exact ht)
  have cs := ck.component hkn hs
  have co := component_connected hkn hs
  have core := h.smaller M cl mlt S ((isClosedIn_of_mem_comps hs).1.trans hk) cs co
  have he : S = M := only_component h hz hi ar hg hb d hd ip K hk tk ck S hs hs' core
  rw [he] at cs co core
  exact ⟨cs,co,core⟩

end JSP621.Leaf
