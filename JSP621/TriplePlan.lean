module
public import JSP621.TripleShared

/-! A prescription plan on three blocks. For a shared arm one of
its two enabling ends is external. For any arm we keep all external
points of the arm and of one chosen enabling end. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {P A : Finset (Occ α)}
  {a b c : Occ α} {p : Occ α → α} {x y z u v : α} {f j : Finset α}

def mid (A : Finset (Occ α)) := A.biUnion Prod.snd
def bases (A : Finset (Occ α)) := A.biUnion Prod.fst
def outer (H : System α) (A : Finset (Occ α)) := del H (mid A)
def tripleArms (H : System α) (A : Finset (Occ α)) := (H \ bases A) \ outer H A

structure Trial (H : System α) (P A : Finset (Occ α)) (p : Occ α → α) : Prop where
  st : Step H H P
  eq : gap H P = 1
  sub : A ⊆ P
  three : A.card = 3
  atPt : ∀ a ∈ A, p a ∈ a.2
  bad : ∀ T, IsTauSet H T → (∀ a ∈ A, p a ∈ T) → False
  notall : ∀ f ∈ tripleArms H A, ∃ a ∈ A, Disjoint f a.2

structure Pointing (H : System α) (A : Finset (Occ α)) (p : Occ α → α) (f : Finset α)
    (a : Occ α) (u h : α) (e : Finset α) : Prop where
  own : a ∈ A
  defc : Defect H H a f u
  atEnd : h ∈ verts a.1 \ a.2
  onBase : e ∈ a.1
  inEdge : h ∈ e
  enable : Enables a u (p a) h

def marker (A : Finset (Occ α)) (f : Finset α) (h : α) := insert h f \ mid A

theorem Valid.of_contact (v : Valid H H a) (s : 0 < score H a.1 a.2)
    (hm : f ∈ H \ a.1) (hf : u ∈ f) (hu : u ∈ a.2) : Defect H H a f u := by
  have no : score H a.1 a.2 ≠ 2 := fun eq =>
    (mem_sdiff.mp hm).2 ((v.intact_iff eq (mem_sdiff.mp hm).1).mpr
      (not_disjoint_iff.mpr ⟨_,hf,hu⟩))
  have ub : score H a.1 a.2 ≤ 2 := Nat.sub_le _ _
  exact ⟨v,by omega,hm,hf,hu⟩

theorem FailedThree.plan (s : FailedThree H P a b c x y z) :
    ∃ A p, Trial H P A p := by
  let A : Finset (Occ α) := {a,b,c}
  let p := fun d : Occ α => if d = a then x else if d = b then y else z
  have pa : p a = x := by simp [p]
  have pb : p b = y := by simp [p,s.ab.symm]
  have pc : p c = z := by simp [p,s.ac.symm,s.bc.symm]
  refine ⟨A,p,s.st,s.eq,s.packing.1,s.packing.2,?_,?_,?_⟩
  · intro d hd
    simp only [A,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · rw [pa];exact s.atA
    · rw [pb];exact s.atB
    rw [pc];exact s.atC
  · intro T ht hit
    apply s.bad
    rw [← pa,← pb,← pc]
    exact ⟨_,ht,insert_subset (hit _ (by simp [A])) (insert_subset (hit _ (by simp [A]))
      (singleton_subset_iff.mpr (hit _ (by simp [A]))))⟩
  intro f hf
  by_contra! no
  have get : ∀ d ∈ A, ∃ u, Defect H H d f u := by
    intro d hd
    obtain ⟨t,ht,hi⟩ := not_disjoint_iff.mp (no d hd)
    obtain ⟨he,ne⟩ := mem_sdiff.mp (mem_sdiff.mp hf).1
    exact ⟨t,(s.st.hp.1.1 _ (s.packing.1 hd)).of_contact (s.st.hp.2.1 _ (s.packing.1 hd))
      (mem_sdiff.mpr ⟨he,fun h => ne (mem_biUnion.mpr ⟨d,hd,h⟩)⟩) ht hi⟩
  obtain ⟨_,va⟩ := get a (by simp [A])
  obtain ⟨_,vb⟩ := get b (by simp [A])
  obtain ⟨_,vc⟩ := get c (by simp [A])
  exact s.common va vb vc

namespace Trial
variable (s : Trial H P A p)
include s

theorem val (ha : a ∈ A) : Valid H H a := s.st.hp.1.1 _ (s.sub ha)
theorem pos (ha : a ∈ A) : 0 < score H a.1 a.2 := s.st.hp.2.1 _ (s.sub ha)
theorem dis (ha : a ∈ A) (hb : b ∈ A) (n : a ≠ b) : Disjoint a.2 b.2 :=
  s.st.hp.1.2 (s.sub ha) (s.sub hb) n
theorem base_dis (ha : a ∈ A) (hb : b ∈ A) (n : a ≠ b) : Disjoint a.1 b.1 :=
  (s.val ha).disjoint_base (s.val hb) (s.dis ha hb n)
    (fun _ he => (s.st.ha.1.card3 _ he).le)

theorem contact (hf : f ∈ tripleArms H A) (ha : a ∈ A) (hu : u ∈ f) (h : u ∈ a.2) :
    Defect H H a f u := by
  obtain ⟨he,ne⟩ := mem_sdiff.mp (mem_sdiff.mp hf).1
  exact (s.val ha).of_contact (s.pos ha)
    (mem_sdiff.mpr ⟨he,fun h => ne (mem_biUnion.mpr ⟨a,ha,h⟩)⟩) hu h

theorem pointing (ha : a ∈ A) (d : Defect H H a f u) :
    ∃ h e, Pointing H A p f a u h e := by
  obtain ⟨h,hh,U,hU,hp,hu,tr⟩ := d.valid.pair (s.atPt a ha) d.inside
  obtain ⟨e,he,hm⟩ := in_verts_iff.mp (mem_sdiff.mp hh).1
  exact ⟨h,e,ha,d,hh,he,hm,U,hU,hp,hu,tr⟩

theorem head_contact {h : α} {e : Finset α} (q : Pointing H A p f a u h e)
    (hb : b ∈ A) (hh : h ∈ b.2) : Defect H H b e h := by
  have ne : a ≠ b := fun n => (mem_sdiff.mp q.atEnd).2 (n ▸ hh)
  exact (s.val hb).of_contact (s.pos hb)
    (mem_sdiff.mpr ⟨q.defc.valid.2.1 q.onBase,disjoint_left.mp (s.base_dis q.own hb ne) q.onBase⟩)
    q.inEdge hh

theorem shared_off {h : α} {e : Finset α} (q : Pointing H A p f a u h e)
    (hb : b ∈ A) (d : Defect H H b f v) : h ∉ b.2 := by
  intro hh
  exact (mem_sdiff.mp q.defc.extra).2
    ((d.unique (s.head_contact q hb hh).extra q.inEdge hh).1 ▸ q.onBase)

theorem small (hf : f ∈ tripleArms H A) : (f ∩ mid A).card ≤ 2 := by
  obtain ⟨a,ha,hd⟩ := s.notall f hf
  let B := A.erase a
  have sub : f ∩ mid A ⊆ B.biUnion (fun b => f ∩ b.2) := by
    intro z hz
    obtain ⟨hz,hi⟩ := mem_inter.mp hz
    obtain ⟨b,hb,hz'⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨fun n => disjoint_left.mp hd hz (n ▸ hz'),hb⟩,
      mem_inter.mpr ⟨hz,hz'⟩⟩
  have lim : ∀ b ∈ B, (f ∩ b.2).card ≤ 1 := by
    intro b hb
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have d := s.contact hf (mem_of_mem_erase hb) hx hx'
    exact (d.unique d.extra hy hy').2.symm
  have lo := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,mul_one,show B = A.erase a by rfl,card_erase_of_mem ha,s.three] at lo
  exact lo

theorem choose_arm (hf : f ∈ tripleArms H A) :
    ∃ a u h e, Pointing H A p f a u h e ∧ 2 ≤ (marker A f h).card := by
  obtain ⟨he,ne⟩ := mem_sdiff.mp hf
  have hm := (mem_sdiff.mp he).1
  have touch : ¬ Disjoint f (mid A) := fun d => ne (mem_filter.mpr ⟨hm,d⟩)
  obtain ⟨u,hu,hi⟩ := not_disjoint_iff.mp touch
  obtain ⟨a,ha,au⟩ := mem_biUnion.mp hi
  obtain ⟨h,e,q⟩ := s.pointing ha (s.contact hf ha hu au)
  have fb := s.st.ha.1.card3 _ hm
  have add := card_sdiff_add_card_inter f (mid A)
  by_cases one : (f ∩ mid A).card ≤ 1
  · exact ⟨a,u,h,e,q,le_trans (by omega : 2 ≤ (f \ mid A).card)
      (card_le_card (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _)))⟩
  have fit : ∀ b v t i, Pointing H A p f b v t i → t ∉ mid A → 2 ≤ (marker A f t).card := by
    intro b v t i d ht
    have n := disjoint_right.mp (d.defc.avoids_ends s.st.cr s.st.ha.edges_nonempty) d.atEnd
    have := s.small hf
    rw [marker,insert_sdiff_of_notMem _ ht,card_insert_of_notMem
      (fun h => n (mem_sdiff.mp h).1)]
    omega
  by_cases out : h ∉ mid A
  · exact ⟨a,u,h,e,q,fit a u h e q out⟩
  obtain ⟨c,hc,ch⟩ := mem_biUnion.mp (not_not.mp out)
  obtain ⟨v,hv,dif⟩ := exists_mem_ne (s := f ∩ mid A) (by omega) u
  obtain ⟨hv,hi'⟩ := mem_inter.mp hv
  obtain ⟨b,hb,bv⟩ := mem_biUnion.mp hi'
  have da := s.contact hf ha hu au
  have db := s.contact hf hb hv bv
  have ab : a ≠ b := fun n => dif (da.unique da.extra hv (n ▸ bv)).2
  obtain ⟨t,i,r⟩ := s.pointing hb db
  refine ⟨b,v,t,i,r,fit b v t i r ?_⟩
  intro ht
  obtain ⟨d,hd,dt⟩ := mem_biUnion.mp ht
  have dne : c ≠ d := by
    rintro rfl
    have dc := s.head_contact q hc ch
    have eq := (dc.unique (s.head_contact r hc dt).extra r.inEdge dt).1
    exact disjoint_left.mp (s.base_dis ha hb ab) q.onBase (eq ▸ r.onBase)
  have ac : a ≠ c := fun n => s.shared_off q ha da (n ▸ ch)
  have bc : b ≠ c := fun n => s.shared_off q hb db (n ▸ ch)
  have ad : a ≠ d := fun n => s.shared_off r ha da (n ▸ dt)
  have bd : b ≠ d := fun n => s.shared_off r hb db (n ▸ dt)
  have cnt := card_le_card (insert_subset ha (insert_subset hb (insert_subset hc
    (singleton_subset_iff.mpr hd))))
  rw [card_insert_of_notMem (by simp [ab,ac,ad]),card_insert_of_notMem (by simp [bc,bd]),
    card_pair dne,s.three] at cnt
  omega
end Trial
end JSP621.Score
