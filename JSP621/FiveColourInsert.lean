module
public import JSP621.FiveColour
public import JSP621.FiveSideGap

/-! A sufficient condition for inserting the row after rotation. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {G J : System α} {x y z : α} {L X S : Finset α}
local notation "T" => insert z (insert x (Singleton.singleton y : Finset α))

theorem Colour.gap (c : Colour G x y z L) (cl : ClassQ G) (sub : J ⊆ G)
    (xy : x ≠ y) (zy : z ≠ y) (yr : y ∉ L) (jt : T ⊆ verts J)
    (lin : ∀ e ∈ G, (e ∩ T).card ≤ 1) : J.card + 3 ≤ (verts J).card := by
  have xt : x ∈ T := by simp
  have yt : y ∈ T := by simp
  obtain ⟨e,ej,xe⟩ := in_verts_iff.mp (jt xt)
  obtain ⟨f,fj,yf⟩ := in_verts_iff.mp (jt yt)
  have fe : f ≠ e := fun eq => xy (card_le_one.mp (lin _ (sub ej)) _
    (mem_inter.mpr ⟨xe,xt⟩) _ (mem_inter.mpr ⟨eq ▸ yf,yt⟩))
  let B := J.erase e
  have bj : B ⊆ J := erase_subset _ _
  have fb : f ∈ B := mem_erase.mpr ⟨fe,fj⟩
  have xb : x ∉ verts B := by
    intro hx
    obtain ⟨r,hb,xr⟩ := in_verts_iff.mp hx
    exact (mem_erase.mp hb).1 (c.low _ (sub (bj hb)) xr _ (sub ej) xe)
  have xj := jt xt
  have out : x ∈ verts J \ verts B := mem_sdiff.mpr ⟨xj,xb⟩
  have pts := card_sdiff_add_card_eq_card (verts_mono bj)
  have edges : B.card + 1 = J.card := card_erase_add_one ej
  obtain ⟨w,we,wl,off⟩ := c.left _ (sub ej) xe
  by_cases wb : w ∈ verts B
  · have wz : w ≠ z := fun eq => off (by simp [eq])
    have bound := side_gap cl (bj.trans sub) (fun _ he =>
      c.mono _ (sub (bj he)) (fun h => xb (mem_verts_of_mem he h)))
      wb wl wz (mem_verts_of_mem fb yf) yr zy.symm
    have := card_pos.mpr (show (verts J \ verts B).Nonempty from ⟨x,out⟩)
    omega
  have bound := sparse_count (cl.1.mono (bj.trans sub)) (sparse_subset cl.2.1 (bj.trans sub))
    (show B.Nonempty from ⟨f,fb⟩)
  have wx : w ≠ x := fun eq => off (by simp [eq])
  have cnt := card_le_card (insert_subset (mem_sdiff.mpr ⟨mem_verts_of_mem ej we,wb⟩)
    (singleton_subset_iff.mpr out))
  rw [card_pair wx] at cnt
  omega

theorem Colour.insert (c : Colour G x y z L) (cl : ClassQ G)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (out : Disjoint L {x,y,z})
    (lin : ∀ e ∈ G, (e ∩ T).card ≤ 1) : ClassQ (insert T G) := by
  have ht : (T).card = 3 := by simp [zx,zy,xy]
  have q := c.free cl ht lin xy zx zy out
  refine ⟨q.1,Exterior.sparse_insert cl.2.1 ?_,q.2⟩
  open Exterior in
    obtain ⟨J,hj,eq⟩ := rank_attained G T
    rcases J.eq_empty_or_nonempty with rfl|jn
    · simp [Exterior.weight,support,ht] at eq
      omega
    have big : J.card + 3 ≤ (support J ∪ T).card := by
      by_cases sub : T ⊆ support J
      · rw [union_eq_left.mpr sub]
        exact c.gap cl hj xy zy (fun h => disjoint_left.mp out h (by simp)) sub lin
      have less := card_lt_card (show support J ⊂ support J ∪ T from
        ⟨subset_union_left,fun h => sub (subset_union_right.trans h)⟩)
      have low := sparse_count (cl.1.mono hj) (sparse_subset cl.2.1 hj) jn
      change J.card + 2 ≤ (support J).card at low
      omega
    unfold Exterior.weight at eq
    omega

local notation "U" => insert X (insert S G)

theorem colour_class (cl : ClassQ G) (lin : IsL3 U)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (xl : x ∉ L) (yl : y ∉ L) (zl : z ∈ L)
    (mono : ∀ e ∈ G, ∀ t ∈ e, ∀ u ∈ e, (t ∈ L ↔ u ∈ L))
    (unique : ∀ e ∈ G, z ∈ e → ∀ f ∈ G, z ∈ f → e = f)
    (xs : x ∈ X) (xf : x ∉ verts (insert S G))
    (xw : ∃ w ∈ X, w ∈ L ∧ w ∉ ({x,y,z} : Finset α))
    (zs : z ∈ S) (sr : ∀ t ∈ S, t ≠ z → t ∉ L)
    (rt : ∀ e ∈ U, (e ∩ T).card ≤ 1) : ClassQ (insert T U) := by
  have su : S ∈ U := mem_insert_of_mem (mem_insert_self _ _)
  have xu : X ∈ U := mem_insert_self _ _
  have nz : z ∉ X := fun h => zx (card_le_one.mp (rt _ xu) _
    (mem_inter.mpr ⟨h,by simp⟩) _ (mem_inter.mpr ⟨xs,by simp⟩))
  have ny : y ∉ X := fun h => xy (card_le_one.mp (rt _ xu) _
    (mem_inter.mpr ⟨xs,by simp⟩) _ (mem_inter.mpr ⟨h,by simp⟩))
  have sz := lin.card3 _ su
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (S.erase z).card by
    rw [card_erase_of_mem zs,sz];decide)
  obtain ⟨pz,ps⟩ := mem_erase.mp hp
  have sn : S ∉ G := fun h => sr p ps pz ((mono _ h _ zs _ ps).mp zl)
  have cl' := bridge_class cl zl (fun h => xf (verts_mono (subset_insert _ _) h))
    mono zs ps (sr p ps pz) sz (fun e he => lin.linear _ (mem_insert_of_mem
      (mem_insert_of_mem he)) _ su (fun eq => sn (eq ▸ he)))
  have cu := cl'.add_leaf xf xs (lin.card3 _ xu) (fun e he => lin.linear _
    (mem_insert_of_mem he) _ xu (fun eq => xf (mem_verts_of_mem he (eq.symm ▸ xs))))
  have only : ∀ b ∈ U, x ∈ b → b = X := fun b hb xb => (mem_insert.mp hb).resolve_right
    (fun h => xf (mem_verts_of_mem h xb))
  have left : ∀ e ∈ G, z ∈ e → ∀ t ∈ e, t ∈ L :=
    fun _ he ze _ te => (mono _ he _ ze _ te).mp zl
  apply Colour.insert (L := L.erase z) _ cu xy zx zy _ rt
  rotate_left
  · apply disjoint_left.mpr
    intro t ht he
    obtain ⟨ne,tl⟩ := mem_erase.mp ht
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact xl tl
    · exact yl tl
    exact ne rfl
  refine ⟨fun _ he xe _ hf xh => (only _ he xe).trans (only _ hf xh).symm,?_,?_,?_,?_⟩
  · intro e he xe
    rw [only _ he xe]
    obtain ⟨w,wx,wl,wo⟩ := xw
    exact ⟨w,wx,mem_erase.mpr ⟨fun eq => wo (by simp [eq]),wl⟩,wo⟩
  · intro e he ye t te ne tl
    have h := (mem_erase.mp tl).2
    rcases mem_insert.mp ((mem_insert.mp he).resolve_left fun eq => ny (eq ▸ ye)) with rfl|eg
    · exact sr _ te ne h
    exact yl ((mono _ eg _ te _ ye).mp h)
  · intro e he no t te nt u ue nu
    simp only [mem_erase,and_iff_right nt,and_iff_right nu]
    rcases mem_insert.mp ((mem_insert.mp he).resolve_left fun eq => no (eq.symm ▸ xs)) with rfl|eg
    · simp [sr _ te nt,sr _ ue nu]
    exact mono _ eg _ te _ ue
  intro e he ze f hf zf ne t te nt u uf nu
  simp only [mem_erase,and_iff_right nt,and_iff_right nu]
  rcases mem_insert.mp ((mem_insert.mp he).resolve_left fun eq => nz (eq ▸ ze)) with rfl|eg <;>
    rcases mem_insert.mp ((mem_insert.mp hf).resolve_left fun eq => nz (eq ▸ zf)) with rfl|fg
  · exact (ne rfl).elim
  · simp [sr _ te nt,left _ fg zf _ uf]
  · simp [left _ eg ze _ te,sr _ uf nu]
  exact (ne (unique _ eg ze _ fg zf)).elim

end JSP621.Score.Five
