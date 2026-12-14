module
public import JSP621.Expand
public import JSP621.MixedEnds

/-! An expanded system with at least eight old vertices cannot have
an intact block through its centre. Both new arms would be base
edges and the old connected system would be trapped on seven points. -/
@[expose] public section
namespace JSP621.Score.Centered
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G : System α}
  {x y t c u v : α} {b : Occ α}
local notation "M" => expansion G x y t c u v
variable (d : Centered H G x y t c u v)
include d

theorem load (I : Finset α) :
    (positions (insert ({c,u,v} : Finset α) G) I).card ≤ (positions M I).card := by
  let F : Finset α := {x,c,u}
  let J : Finset α := {y,c,v}
  have nx : x ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have ny : y ∉ verts G := fun h => disjoint_left.mp d.data.fresh h (by simp)
  have xl : x ∉ J := by
    intro h
    have a := mem_inter.mpr ⟨h,show x ∈ ({t,x,y} : Finset α) by simp⟩
    rw [show J ∩ {t,x,y} = {y} from d.data.second,mem_singleton] at a
    exact d.data.xy a
  have nf : F ∉ insert J G := by
    intro h
    have a := mem_verts_of_mem h (show x ∈ F by simp [F])
    rw [verts_insert,mem_union] at a
    exact a.elim xl nx
  have nj : J ∉ G := fun h => ny (mem_verts_of_mem h (by simp [J]))
  have nt : ({t,x,y} : Finset α) ∉ insert F (insert J G) :=
    fun h => d.data.fresh_leaf (mem_verts_of_mem h (by simp))
  have s : ({c,u,v} : Finset α) ∩ I ⊆ (F ∩ I) ∪ (J ∩ I) := by
    intro p hp
    simp only [F,J,mem_insert,mem_singleton,mem_union,mem_inter] at hp ⊢
    tauto
  have h := (card_le_card s).trans (card_union_le _ _)
  unfold expansion Leaf.swap positions
  rw [card_sigma,card_sigma,sum_insert d.base.new,sum_insert nt,sum_insert nf,sum_insert nj]
  change _ ≤ _ + ((F ∩ I).card + ((J ∩ I).card + _))
  omega

theorem scored (old : ∀ b, Valid G (insert ({c,u,v} : Finset α) G) b →
    2 ≤ (positions (insert ({c,u,v} : Finset α) G \ b.1) b.2).card)
    (vb : Valid M M b) (pos : 0 < score M b.1 b.2) : c ∈ b.2 := by
  have r := d.data.restrict (Subset.refl M) vb
  have h3 : ∀ e ∈ M, e.card ≤ 3 := fun _ h => (d.closed.1.1.card3 _ h).le
  by_contra nc
  have nx := disjoint_right.mp r.2 (show x ∈ ({t,x,y} : Finset α) by simp)
  have ny := disjoint_right.mp r.2 (show y ∈ ({t,x,y} : Finset α) by simp)
  have sub : b.1 ⊆ G := by
    intro e he
    have a := r.1 he
    simp only [mem_insert] at a
    rcases a with rfl|rfl|a
    · have xc : x = c := vb.one_outside h3 he (by simp) nx (by simp) nc
      exact absurd (xc ▸ d.inside (mem_insert_self _ _)) (show x ∉ verts G from
        fun h => disjoint_left.mp d.data.fresh h (by simp))
    · have yc : y = c := vb.one_outside h3 he (by simp) ny (by simp) nc
      exact absurd (yc ▸ d.inside (mem_insert_self _ _)) (show y ∉ verts G from
        fun h => disjoint_left.mp d.data.fresh h (by simp))
    exact a
  have sub' := sub.trans (subset_insert ({c,u,v} : Finset α) G)
  have a := old b ⟨sub,sub',vb.2.2⟩
  have p := pos_cut sub' b.2
  have q := pos_cut vb.1 b.2
  have l := d.load b.2
  unfold score at pos
  omega

theorem intact (vb : Valid M M b) (cb : c ∈ b.2)
    (s : score M b.1 b.2 = 2) : (verts G).card ≤ 7 := by
  have r := d.data.restrict (Subset.refl M) vb
  have hf : ({x,c,u} : Finset α) ∈ b.1 :=
    (vb.intact_iff s (by simp [expansion,Leaf.swap])).mpr
      (not_disjoint_iff.mpr ⟨c,by simp,cb⟩)
  have hj : ({y,c,v} : Finset α) ∈ b.1 :=
    (vb.intact_iff s (by simp [expansion,Leaf.swap])).mpr
      (not_disjoint_iff.mpr ⟨c,by simp,cb⟩)
  have ends : ({x,y} : Finset α) = verts b.1 \ b.2 := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_sdiff.mpr ⟨mem_verts_of_mem hf (by simp),
        disjoint_right.mp r.2 (by simp)⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr
          ⟨mem_verts_of_mem hj (by simp),disjoint_right.mp r.2 (by simp)⟩))
    rw [vb.end_count,card_pair d.data.xy]
  have sub : G ⊆ M := by
    intro e he
    simp [expansion,Leaf.swap,he]
  have into : verts (G ∩ b.1) ⊆ b.2 := by
    intro p hp
    by_contra np
    have a := mem_sdiff.mpr ⟨verts_mono inter_subset_right hp,np⟩
    rw [← ends] at a
    exact disjoint_left.mp d.data.fresh (verts_mono inter_subset_left hp) (mem_insert_of_mem a)
  have outside : Disjoint (verts (G ∩ b.1)) (verts (G \ b.1)) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,he,pe⟩ := in_verts_iff.mp hq
    obtain ⟨eg,ne⟩ := mem_sdiff.mp he
    exact ne ((vb.intact_iff s (sub eg)).mpr (not_disjoint_iff.mpr ⟨p,pe,into hp⟩))
  have all : G ⊆ b.1 := by
    by_contra no
    obtain ⟨e,he,ce⟩ := in_verts_iff.mp (d.inside (mem_insert_self _ _))
    have one : (G ∩ b.1).Nonempty := ⟨e,mem_inter.mpr ⟨he,(vb.intact_iff s (sub he)).mpr
      (not_disjoint_iff.mpr ⟨c,ce,cb⟩)⟩⟩
    have n := d.co.2 _ _ one (sdiff_nonempty.mpr no)
      (disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 (mem_inter.mp p).2)
      (by ext; simp)
    rw [disjoint_iff_inter_eq_empty.mp outside,card_empty] at n
    omega
  rw [inter_eq_left.mpr all] at into
  exact (card_le_card into).trans vb.seven.le
end JSP621.Score.Centered
