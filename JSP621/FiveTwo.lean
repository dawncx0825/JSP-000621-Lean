module
public import JSP621.FiveCost

/-! Both two-double configurations are impossible by a single omitted
arm in a rim deletion. For the first configuration omit 03 and prescribe
1. This avoids a separate simultaneous prescription hypothesis. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {e f T U : Finset α} {P Q R S : Finset ℕ} {i : ℕ}
local notation "B" => (del N (verts A))
local notation "V" => (verts A)

def Locked (N A : System α) (g : ℕ → α) (P : Finset ℕ) :=
  ∀ e ∈ N \ A, track g e = P → ∀ U, IsTauSet (del N (verts A)) U → Disjoint e U

variable (a : FiveFrame N A g)
include a
theorem lock (s : hitsAll S five) (n : S.card ≤ 3)
    (rest : hitsAll S ((groups N A g).erase P)) : Locked N A g P :=
  fun _ he eq _ => a.locked s n rest he eq

theorem saving_at (hp : P ∈ groups N A g) (hi : i ∈ rim) (out : i ∉ P)
    (cost : tau N = tau B + 4) :
    ∃ T ∈ seven.powersetCard 3, i ∈ T ∧ hitsAll T five ∧
      ∀ Q ∈ groups N A g, Q ≠ P → Locked N A g Q → (Q ∩ T).Nonempty := by
  obtain ⟨e,⟨he,ep⟩,_⟩ := a.edge_for hp
  let J := del N {g i}
  have ej : e ∈ J := mem_filter.mpr ⟨(mem_sdiff.mp he).1,disjoint_singleton_right.mpr
    (fun h => out (ep ▸ (mem_filter.mpr ⟨hi,h⟩ : i ∈ track g e)))⟩
  have sj : J ⊂ N := del_strict (verts_mono a.sub (a.point hi).1)
  have tj := a.crit.strict_drop a.nonempty sj
  have cj := (a.del_ok _ hi).2.1 _ ej
  change tau (J.erase e) < tau J at cj
  obtain ⟨U,hu,_⟩ := exists_tauSet (E:=J.erase e) fun _ h =>
    a.nonempty _ (sj.1 (mem_of_mem_erase h))
  let T := insert (g i) U
  have tr : IsTransversal (N.erase e) T := by
    intro f hf
    obtain ⟨fe,fn⟩ := mem_erase.mp hf
    by_cases hit : g i ∈ f
    · exact ⟨g i,mem_inter.mpr ⟨hit,mem_insert_self _ _⟩⟩
    obtain ⟨x,hx⟩ := hu.1 f (mem_erase.mpr ⟨fe,mem_filter.mpr
      ⟨fn,disjoint_singleton_right.mpr hit⟩⟩)
    exact ⟨x,inter_subset_inter (Subset.refl _) (subset_insert _ _) hx⟩
  have fa := a.chosen_covers (T:=T) fun r hr => tr _ (mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp he).2 (eq ▸ hr),a.sub hr⟩)
  obtain ⟨j,jp⟩ := (group_iff.mp hp).1
  have je := mem_filter.mp (ep.symm ▸ jp : j ∈ track g e)
  have fb := exterior_hit (N:=N) (A:=A) (T:=T) fun r hr => tr _ (mem_erase.mpr
    ⟨fun eq => disjoint_left.mp (mem_filter.mp hr).2 (eq.symm ▸ je.2) (a.point je.1).1,
      (mem_filter.mp hr).1⟩)
  have sub : chosen g T ⊆ seven := filter_subset _ _
  have low := need_three _ (mem_powerset.mpr sub) fa
  have := tau_le_card fb
  have := a.chosen_card T
  have := hu.2
  have size : T.card ≤ U.card + 1 := card_insert_le _ _
  have nt : (chosen g T).card = 3 := by omega
  have opt : IsTauSet B (T \ V) := ⟨fb,by omega⟩
  refine ⟨chosen g T,mem_powersetCard.mpr ⟨sub,nt⟩,mem_filter.mpr
    ⟨(show rim ⊆ seven by decide) hi,mem_insert_self _ _⟩,fa,?_⟩
  intro Q hq ne avoid
  obtain ⟨f,⟨hf,fq⟩,_⟩ := a.edge_for hq
  have fe : f ≠ e := fun eq => ne (fq.symm.trans (eq ▸ ep))
  obtain ⟨x,hx⟩ := tr _ (mem_erase.mpr ⟨fe,(mem_sdiff.mp hf).1⟩)
  obtain ⟨xf,xt⟩ := mem_inter.mp hx
  have xv : x ∈ V := by
    by_contra no
    exact disjoint_left.mp (avoid f hf fq _ opt) xf (mem_sdiff.mpr ⟨xt,no⟩)
  obtain ⟨k,hk,rfl⟩ := a.rim_of_external hf xf xv
  rw [← fq]
  exact ⟨k,mem_inter.mpr ⟨mem_filter.mpr ⟨hk,xf⟩,mem_filter.mpr
    ⟨(show rim ⊆ seven by decide) hk,xt⟩⟩⟩

private theorem impossible (cost : tau N = tau B + 4) (hi : i ∈ rim)
    (hp : P ∈ groups N A g) (ip : i ∉ P) (hq : Q ∈ groups N A g)
    (hr : R ∈ groups N A g) (qp : Q ≠ P) (rp : R ≠ P)
    (q : Locked N A g Q) (r : Locked N A g R)
    (check : ∀ T ∈ seven.powersetCard 3, i ∈ T → hitsAll T five →
      (Q ∩ T).Nonempty → (R ∩ T).Nonempty → False) : False := by
  obtain ⟨T,ht,it,hit,must⟩ := a.saving_at hp hi ip cost
  exact check T ht it hit (must _ hq qp q) (must _ hr rp r)

theorem no_opposite (eq : doubles N A g = {{0,3},{1,2}}) : False := by
  have full := a.groups_eq
  rw [eq] at full
  have cost := a.four (S:={0,2,4,5}) (by decide) (by decide) (by rw [full];decide)
  have q := a.lock (S:={0,2,5}) (P:={4}) (by decide) (by decide) (by rw [full];decide)
  have r := a.lock (S:={1,3,4}) (P:={5}) (by decide) (by decide) (by rw [full];decide)
  exact a.impossible (i:=1) (P:={0,3}) cost (by decide) (by rw [full];decide)
    (by decide) (by rw [full];decide) (by rw [full];decide) (by decide) (by decide)
    q r (by decide +kernel)

theorem no_near (eq : doubles N A g = {{0,3},{2,5}}) : False := by
  have full := a.groups_eq
  rw [eq] at full
  have cost := a.four (S:={0,1,2,4}) (by decide) (by decide) (by rw [full];decide)
  have q := a.lock (S:={1,2,4}) (P:={0,3}) (by decide) (by decide) (by rw [full];decide)
  have r := a.lock (S:={1,3,4}) (P:={2,5}) (by decide) (by decide) (by rw [full];decide)
  exact a.impossible (i:=4) (P:={1}) cost (by decide) (by rw [full];decide)
    (by decide) (by rw [full];decide) (by rw [full];decide) (by decide) (by decide)
    q r (by decide +kernel)

theorem perfect (eq : doubles N A g = {{0,3},{2,5},{1,4}}) :
    tau N = tau B + 4 ∧ ∀ P ∈ groups N A g, Locked N A g P := by
  have full := a.groups_eq
  rw [eq] at full
  refine ⟨a.four (S:={0,1,2,4}) (by decide) (by decide) (by rw [full];decide),?_⟩
  intro P hp
  have same : groups N A g = {{0,3},{2,5},{1,4}} := by rw [full];decide
  rw [same,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact a.lock (S:={1,2,4}) (by decide) (by decide) (by rw [full];decide)
  · exact a.lock (S:={1,3,4}) (by decide) (by decide) (by rw [full];decide)
  exact a.lock (S:={0,2,5}) (by decide) (by decide) (by rw [full];decide)

end JSP621.Score.FiveFrame
