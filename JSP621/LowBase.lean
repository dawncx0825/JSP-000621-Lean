module
public import JSP621.P3Arm
public import JSP621.EssentialClean

/-!
A connected essential deletion next to a low pair. We use only linearity
in the host. All induction is inside the admissible deletion.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H B G K : System α} {x : α}
  {k : Fin 3} {g : ℕ → α} {a : Occ α} {e f : Finset α}

private theorem low_one (h : EssentialHost H x) (s : K ⊂ H) (sc : K ⊆ del H {x})
    (ck : Critical K) (co : Connected K) (low : LeafHit H K) (v : value unitCost K = 2)
    (cnt : (incidences H K).card = 6) : P3One H K := by
  obtain ⟨Q,hq⟩ := exists_maximizing H K
  have num := h.ih K sc ck co Q hq
  have bd := num.1.resolve_right (fun a => low.incompatible (h.adm.mono sc) a.2.2)
  have budget := low.free.contact_lt h.rob s.1 hq
  have le : amount K Q ≤ 2 * Q.card := total_le_twice K Q Prod.fst Prod.snd
  unfold excess at bd
  have nn : Nonnegative unitCost H K := (nonnegative_iff hq).mpr (by unfold excess;omega)
  have ex : ∃ a ∈ Q, score K a.1 a.2 = 2 := by
    by_contra! no
    have all : ∀ a ∈ Q, score K a.1 a.2 = 1 := by
      intro a ha
      have := hq.2.1 a ha
      have := no a ha
      have : score K a.1 a.2 ≤ 2 := Nat.sub_le _ _
      omega
    have eq : amount K Q = Q.card := by
      unfold amount total
      rw [sum_congr rfl all,sum_const,smul_eq_mul,mul_one]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact no a ha (num.2 (by unfold excess;omega) a ha)
  obtain ⟨a,ha,full⟩ := ex
  exact ⟨co,a,hq.1.1 a ha,full,nn⟩

private theorem exterior_connected (ha : Valid H B a) (s : score B a.1 a.2 = 2)
    (cf : CutFree B) (ne : G.Nonempty) (eq : G = del B a.2) : Connected G := by
  subst G
  have union : del B a.2 ∪ a.1 = B := by
    ext e
    simp only [mem_union,del,mem_filter]
    exact ⟨fun h => h.elim And.left (fun he => ha.2.1 he),fun he =>
      or_iff_not_imp_left.mpr (fun no => (ha.intact_iff s he).mpr (fun d => no ⟨he,d⟩))⟩
  have dis : Disjoint (del B a.2) a.1 := disjoint_left.mpr fun e he h =>
    (ha.intact_iff s (mem_filter.mp he).1).mp h (mem_filter.mp he).2
  have ends2 : (verts a.1 \ a.2).card ≤ 2 := by
    obtain ⟨_,_,b,f,hf,hE,hI⟩ := (show Valid H B a from ha)
    rw [ha.ends hE hI hf]
    exact card_image_le.trans (by decide)
  refine ⟨ne,?_⟩
  intro A D na nd ad un
  by_contra! neg
  have far := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (verts A ∩ verts D).card = 0 by omega))
  have touch : ∀ U V : System α, U.Nonempty → V.Nonempty → Disjoint U V →
      U ∪ V = del B a.2 → Disjoint (verts U) (verts V) →
      2 ≤ (verts U ∩ (verts a.1 \ a.2)).card := by
    intro U V nu nv sep both sv
    have us : U ⊆ del B a.2 := both ▸ subset_union_left
    have h := cf.2 U (V ∪ a.1) nu (nv.mono subset_union_left)
      (disjoint_union_right.mpr ⟨sep,dis.mono_left us⟩) (by rw [← union_assoc,both,union])
    rw [verts_union] at h
    refine h.trans (card_le_card ?_)
    intro t ht
    obtain ⟨tu,ta⟩ := mem_inter.mp ht
    exact mem_inter.mpr ⟨tu,mem_sdiff.mpr ⟨(mem_union.mp ta).resolve_left
      (disjoint_left.mp sv tu),disjoint_left.mp (disjoint_verts_del B _)
        (verts_mono us tu)⟩⟩
  have left := touch A D na nd ad un far
  have right := touch D A nd na ad.symm ((union_comm ..).trans un) far.symm
  let E := verts a.1 \ a.2
  have sm := card_le_card (show (verts A ∩ E) ∪ (verts D ∩ E) ⊆ E from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (far.mono inter_subset_left inter_subset_left)] at sm
  unfold E at sm
  omega

structure LowBase (H B : System α) (x : α) (k : Fin 3) (g : ℕ → α) : Prop where
  hl : IsL3 H
  star : B = del H {x}
  gone : verts H \ verts B = {x}
  three : (H \ B).card = 3
  one : tau H = tau B + 1
  inj : Set.InjOn g ↑(ends ∪ interior)
  block : edges k g ⊆ B
  intact : score B (edges k g) (inside g) = 2
  contacts : 3 ≤ (positions (H \ B) (inside g)).card
  drop : tau B = tau (del B (inside g)) + 3
  avail : ∀ y ∈ verts B \ inside g, Available (del B (inside g)) y
  outside : verts (del B (inside g)) = verts B \ inside g
  rest : B = del B (inside g) ∪ edges k g
  connected : Connected (del B (inside g))
  value1 : value unitCost (del B (inside g)) = 1

def LowBase.Missing (H B : System α) (g : ℕ → α) : Prop :=
  ∃ j ∈ H \ B, Disjoint j (inside g)

theorem low_near (hl : IsL3 H) (he : e ∈ H) (xe : x ∈ e)
    (off : ∀ z ∈ e, z ≠ x → deg H z = 2) : NearLow H x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e.erase x).card by
    rw [card_erase_of_mem xe,hl.card3 _ he];decide)
  obtain ⟨ne,ye⟩ := mem_erase.mp hy
  exact ⟨e,he,xe,y,ye,ne.symm,(off _ ye ne).le⟩

theorem EssentialHost.intact_base (h : EssentialHost H x) (dx : deg H x = 3)
    (hx : x ∈ verts H) (cr : Critical (del H {x})) (v : value unitCost (del H {x}) = 2)
    (lost : verts H \ verts (del H {x}) = {x}) (drop1 : tau H = tau (del H {x}) + 1)
    (one : P3One H (del H {x})) : ∃ k g, LowBase H (del H {x}) x k g := by
  let B := del H {x}
  have sub : B ⊂ H := del_strict hx
  have hn := h.adm.edges_nonempty
  obtain ⟨co,a,ha,full,nn⟩ := one
  have three := h.rob.intact sub.1 ha full
  obtain ⟨ho,hb,k,g,hg,e,i⟩ := (show Valid H B a from ha)
  rw [e] at ho hb
  have star : (H \ B).card = 3 := by
    have cnt : H.card = B.card + deg H x := card_eq_card_del_add_deg H x
    rw [card_sdiff_of_subset sub.1];omega
  have full' : score B (edges k g) (inside g) = 2 := by rw [← e,← i];exact full
  have scored : (Block.contacts B k g).card ≤ 1 := by
    change 2 - (Block.contacts B k g).card = 2 at full'
    omega
  have drop : tau B = tau (del B (inside g)) + 3 := Block.drop cr hn hg hb scored
  have av := scored_exterior_available unitCost (fun _ _ => le_rfl) co hn cr
    (fun t ht => (h.lin.card3 t (sub.1 ht)).le) (fun D hd => h.ih D hd.1)
    nn hg ho hb scored
  have out : verts (del B (inside g)) = verts B \ inside g := by
    have ds := disjoint_verts_del B (inside g)
    exact Subset.antisymm (fun _ hy => mem_sdiff.mpr ⟨verts_mono (del_subset _ _) hy,
      disjoint_left.mp ds hy⟩) (fun y hy => available_mem (av y hy))
  have diff : B \ del B (inside g) = edges k g := by
    rw [← e,← i]
    ext t
    simp only [mem_sdiff,del,mem_filter]
    have ss : t ∈ a.1 → t ∈ B := fun ht => ha.2.1 ht
    have iff := fun ht : t ∈ B => ha.intact_iff full ht
    tauto
  have val : value unitCost (del B (inside g)) = 1 := by
    have me := card_sdiff_add_card_eq_card (del_subset B (inside g))
    rw [diff,← e,ha.six] at me
    have nv := card_sdiff_add_card_eq_card (interior_support hb)
    rw [← out] at nv
    have sev : (inside g).card = 7 := i ▸ ha.seven
    change value unitCost B = 2 at v
    rw [ordinary_value] at v ⊢
    omega
  have ne : (del B (inside g)).Nonempty := by
    by_contra! no
    rw [no] at val
    simp [value,tau_empty,verts] at val
  have rest := sdiff_union_of_subset (del_subset B (inside g))
  rw [diff,union_comm] at rest
  refine ⟨k,g,h.lin,rfl,lost,star,drop1,hg,hb,full',?_,drop,av,
    out,rest.symm,exterior_connected ha full (cr.cutFree hn co) ne (by rw [i]),val⟩
  rw [← i]
  exact three

theorem EssentialHost.near_base (h : EssentialHost H x) (dx : deg H x = 3)
    (hx : x ∈ verts H) (low : NearLow H x)
    (co : Connected (del H {x})) :
    ∃ k g, LowBase H (del H {x}) x k g := by
  let B := del H {x}
  obtain ⟨cr,v,_,cnt,c,d,_⟩ := h.clean hx dx low
  have sub : B ⊂ H := d.strict hx
  have hn := h.adm.edges_nonempty
  obtain ⟨C,hc,leaf⟩ := d.leaf dx
  rw [comps_eq_singleton co h.adm,mem_singleton] at hc
  subst C
  obtain ⟨_,a,ha,full,nn⟩ := low_one h sub (Subset.refl _) cr co leaf v cnt
  exact h.intact_base dx hx cr v d.lost d.drop ⟨co,a,ha,full,nn⟩

end JSP621.Score
