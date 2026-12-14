module
public import JSP621.SharedPath
public import JSP621.SharedBlock
public import JSP621.SharedModelShape

/-! An intact block cannot have the identified port in its
interior. On the circuit side we use the tight exterior family.
On the five-edge side we need high neighbours only on that side. -/
@[expose] public section
namespace JSP621.Score.SharedFrame
open E757 PA757 Finset Packing Block Obstruction FiveFrame Merge
open Five (top bot fold model model_inj model_sub low_row)
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {b : Occ α} {x : α} {e : Finset α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "M" => model N A g
local notation "R" => merged (N \ A) (g 0) (g 3)
variable (a : SharedFrame N A g)
include a

private theorem high_away (cl : ClassQ M) (vb : Valid M M b) (full : score M b.1 b.2 = 2)
    (xi : x ∈ b.2) (xa : x ∉ verts A) (high : 3 ≤ deg N x) : 3 ≤ deg b.1 x := by
  have old : N.filter (x ∈ ·) ⊆ N \ A := fun _ he =>
    mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun ea => xa (mem_verts_of_mem ea (mem_filter.mp he).2)⟩
  apply high.trans
  apply card_le_card_of_injOn (Finset.image (fold g))
  · intro u hu
    have hit : x ∈ u.image (fold g) := mem_image.mpr ⟨x,(mem_filter.mp hu).2,a.fixed xa⟩
    exact mem_filter.mpr ⟨(vb.intact_iff full (model_sub (mem_image_of_mem _ (old hu)))).mpr
      (not_disjoint_iff.mpr ⟨x,hit,xi⟩),hit⟩
  exact (model_inj a.model_old_linear (cl.sub model_sub).1.1).mono (coe_subset.mpr old)

omit a in
private theorem second (vb : Valid M M b) (he : e ∈ b.1) (z : α) :
    ∃ x ∈ e, x ∈ b.2 ∧ x ≠ z := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (vb.two_inside he)
  by_cases bad : x = z
  · exact ⟨y,(mem_inter.mp hy).1,(mem_inter.mp hy).2,fun eq => ne (bad.trans eq.symm)⟩
  exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2,bad⟩

private theorem high_z (vb : Valid M M b) (full : score M b.1 b.2 = 2)
    (zi : g 0 ∈ b.2) : 3 ≤ deg b.1 (g 0) := by
  have arm : ∀ i ∈ ({0,3} : Finset ℕ), insert (g 0) (P i) ∈ R := by
    intro i hi
    have ed := a.fold_arm ((show ({0,3} : Finset ℕ) ⊆ rim by decide) hi)
    rcases mem_insert.mp hi with rfl|m
    · rwa [Five.fold,send,ite_eq_right (a.pair_ne (by decide) (by decide) (by decide))] at ed
    obtain rfl := mem_singleton.mp m
    rwa [Five.fold,send,ite_eq_left rfl] at ed
  have er := arm 0 (by decide)
  have fr := arm 3 (by decide)
  have ne : insert (g 0) (P 0) ≠ insert (g 0) (P 3) := by
    intro same
    have fresh : ∀ i, g 0 ∉ P i := fun i h => (mem_sdiff.mp h).2 (a.point (by decide)).1
    have eq := congrArg (fun S : Finset α => S.erase (g 0)) same
    exact a.distinct (i:=0) (j:=3) (by decide) (by decide) (by decide)
      (by simpa only [erase_insert (fresh _)] using eq)
  have hit : ∀ e ∈ M, g 0 ∈ e → e ∈ b.1.filter (g 0 ∈ ·) := fun _ he hz =>
    mem_filter.mpr ⟨(vb.intact_iff full he).mpr (not_disjoint_iff.mpr ⟨_,hz,zi⟩),hz⟩
  have sub : {top g,insert (g 0) (P 0),insert (g 0) (P 3)} ⊆ b.1.filter (g 0 ∈ ·) :=
    insert_subset (hit _ (mem_insert_self _ _) (mem_insert_self _ _))
      (insert_subset (hit _ (model_sub er) (mem_insert_self _ _))
        (singleton_subset_iff.mpr (hit _ (model_sub fr) (mem_insert_self _ _))))
  have te : top g ≠ insert (g 0) (P 0) := fun eq => a.model_top (mem_insert_of_mem (eq.symm ▸ er))
  have tf : top g ≠ insert (g 0) (P 3) := fun eq => a.model_top (mem_insert_of_mem (eq.symm ▸ fr))
  exact le_trans (by simp [te,tf,ne]) (card_le_card sub)

theorem model_no_intact (safe : Safe N A g) (cl : ClassQ M) (vb : Valid M M b)
    (full : score M b.1 b.2 = 2) (zi : g 0 ∈ b.2) : False := by
  have ez := a.fold_arm (by decide : 0 ∈ rim)
  rw [Five.fold,send,ite_eq_right (a.pair_ne (by decide) (by decide) (by decide))] at ez
  have eb := (vb.intact_iff full (model_sub ez)).mpr
    (not_disjoint_iff.mpr ⟨_,mem_insert_self _ _,zi⟩)
  obtain ⟨x,xe,xi,nx⟩ := second vb eb (g 0)
  have xp := (mem_insert.mp xe).resolve_left nx
  obtain ⟨high,tight|⟨f,hf,xf,n0,n3,df,other⟩⟩ := safe x xp
  · obtain ⟨J,sub,xj,many,thin⟩ := tight
    exact vb.avoid_tight full cl (fun _ he => model_sub (a.raw (sub he))) many thin xj xi
  have fix : ∀ y ∈ f, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => n3 (eq ▸ h))
  have fr : f ∈ R := mem_image.mpr ⟨f,hf,(image_congr fix).trans image_id⟩
  have fb := (vb.intact_iff full (model_sub fr)).mpr (not_disjoint_iff.mpr ⟨_,xf,xi⟩)
  obtain ⟨y,yf,yi,ny⟩ := second vb fb x
  have nz : y ≠ g 0 := fun eq => n0 (eq ▸ yf)
  have ya : y ∉ verts A := by
    intro ya
    have bot_no : bot g ∉ b.1 := by
      intro hb
      have zero : g 0 ∉ bot g := by
        simp only [bot,mem_insert,mem_singleton]
        rintro (m|m|m) <;> exact (a.pair_ne (by decide) (by decide) (by decide)) m
      have two := (low_row vb hb (fun u hu => (E757.deg_mono vb.1 _).trans
        ((a.model_load.2 _ (mem_union_right _ hu)).2 (fun eq => zero (eq ▸ hu))))
        _ (mem_insert_self _ _)).2.trans ((E757.deg_mono vb.1 _).trans a.model_load.1)
      omega
    have top_no := disjoint_left.mp df yf
    have sub : b.1.filter (y ∈ ·) ⊆ (R).filter (y ∈ ·) := by
      intro u hu
      obtain ⟨hu,yu⟩ := mem_filter.mp hu
      have em := vb.1 hu
      simp only [Five.model,mem_insert] at em
      rcases em with rfl|rfl|em
      · exact (top_no yu).elim
      · exact (bot_no hu).elim
      exact mem_filter.mpr ⟨em,yu⟩
    have low := (card_le_card sub).trans (a.model_low ya nz)
    have hi := (show Valid M b.1 b from ⟨vb.1,Subset.refl _,vb.2.2⟩).degree yi
    have := hi.trans low
    omega
  exact vb.high_limit zi xi yi nx.symm nz.symm ny.symm (a.high_z vb full zi)
    (a.high_away cl vb full xi (mem_sdiff.mp xp).2 high)
    (a.high_away cl vb full yi ya (other y yf (fun eq => ya (eq.symm ▸ (a.point (by decide)).1))))

end JSP621.Score.SharedFrame
