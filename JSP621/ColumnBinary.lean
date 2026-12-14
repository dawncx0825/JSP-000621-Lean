module
public import JSP621.ColumnPay
public import JSP621.ColumnPivot

/-! The shortened pair is padded by one fresh leaf before expanding
the marked arm. Keeping this leaf out of the old packing rules out
the intact exceptional configuration. -/
@[expose] public section
namespace JSP621.Score.ColumnBill
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C : System α} {z : α}
  {T V X : Finset α} {fee : α → ℕ}
local notation "O" => erase (erase C X) T
variable (d : ColumnBill H C z T V X fee)
include d

theorem pair_bound (xc : X ∈ C) (two : X.card = 2) (tc : T ∈ C) :
    ∃ Q, Family (columnBase C T V X) C Q ∧ gap C Q ≤ 8 := by
  have cl := d.cl
  rw [columnOrd,ite_eq_left two] at cl
  have sub : O ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have xm : X ∈ C \ O := mem_sdiff.mpr ⟨xc,fun m => notMem_erase _ _ (mem_of_mem_erase m)⟩
  have tx : T ≠ X := fun eq => d.zx (eq ▸ d.zt)
  have remain : ∀ e ∈ C \ O, e ≠ X → e = T := by
    intro e he ex
    by_contra et
    exact (mem_sdiff.mp he).2 (mem_erase.mpr ⟨et,mem_erase.mpr ⟨ex,(mem_sdiff.mp he).1⟩⟩)
  have few : (C \ O).card ≤ 2 := by
    refine (card_le_card (show C \ O ⊆ {X,T} from ?_)).trans card_le_two
    intro e he
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (remain e he)
  have other : ∀ e ∈ C \ O, e ≠ X → e.card = 3 ∧
      ∃ J ⊆ e, J.card = 2 ∧ ∀ f ∈ O, ¬ J ⊆ f := by
    intro e he ex
    rw [remain _ he ex]
    obtain ⟨J,jt,nj⟩ := exists_subset_card_eq (show 2 ≤ T.card by rw [d.three];decide)
    refine ⟨d.three,J,jt,nj,fun f hf jf => ?_⟩
    have le := (card_le_card (subset_inter jf jt)).trans
      (d.linear f (sub hf) (mem_erase.mp hf).1)
    omega
  obtain ⟨U,nu,ds⟩ := d.pool
  obtain ⟨t,tu⟩ := card_pos.mp (show 0 < U.card by omega)
  have fresh := disjoint_left.mp ds tu
  let F := insert t X
  let L := insert F (C.erase X)
  let K := insert F (O)
  obtain ⟨m,n,v,vl,_,dt,_⟩ := pad_pair sub cl d.cr d.co xm two few other fresh
  change Markable L K at m
  change size L = size C + 1 at n
  change value unitCost L = value unitCost C - 2 at v
  change verts L = insert t (verts C) at vl
  have tf : t ∈ F := mem_insert_self _ _
  have fc : F ∉ C := fun h => fresh (mem_verts_of_mem h tf)
  have ft : F ≠ T := fun eq => fc (eq.symm ▸ tc)
  have tl : T ∈ L := mem_insert_of_mem (mem_erase.mpr ⟨tx,tc⟩)
  have fl : F ∈ L := mem_insert_self _ _
  have classL : ClassQ (L.erase T) := by
    have eq : L.erase T = K := by
      ext e
      simp only [L,K,mem_insert,mem_erase]
      grind only
    rw [eq]
    exact m.cl
  have nz : t ∉ T := fun h => fresh (mem_verts_of_mem tc h)
  have lin : ∀ e ∈ L, e ≠ T → (e ∩ T).card ≤ 1 := by
    intro e he et
    rcases mem_insert.mp he with rfl|he
    · have st : F ∩ T ⊆ X ∩ T := fun _ h =>
        mem_inter.mpr ⟨(mem_insert.mp (mem_inter.mp h).1).resolve_left fun eq =>
          nz (eq ▸ (mem_inter.mp h).2),(mem_inter.mp h).2⟩
      exact (card_le_card st).trans (d.linear X xc tx.symm)
    exact d.linear e (mem_of_mem_erase he) et
  have low : ∀ x ∈ V, x ≠ z → deg L x ≤ 2 := by
    intro x xv xz
    by_cases xt : x = t
    · rw [xt];exact dt.le.trans (by decide)
    have no : x ∉ F := fun h =>
      (mem_insert.mp h).elim xt (disjoint_left.mp d.separate xv)
    have s : L.filter (x ∈ ·) ⊆ C.filter (x ∈ ·) := by
      intro e he
      obtain ⟨he,xe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_of_mem_erase ((mem_insert.mp he).resolve_left
        (fun eq => no (eq ▸ xe))),xe⟩
    exact (card_le_card s).trans (d.low _ xv xz)
  have pool : ∃ W : Finset α, 3 ≤ W.card ∧ Disjoint W (verts L) := by
    refine ⟨U.erase t,by have := card_erase_add_one tu;omega,?_⟩
    rw [vl]
    exact disjoint_insert_right.mpr ⟨notMem_erase _ _,ds.mono_left (erase_subset _ _)⟩
  have := d.small
  have res := d.first.pivot tl d.three d.zt classL m.cr m.co lin d.zv low
    (by omega) pool ft (fun _ => ⟨t,tf,dt⟩)
  obtain ⟨Q,hq,le⟩ := res.resolve_right (fun h => h.1 fl)
  have kept : ∀ a ∈ Q, a.1 ⊆ columnBase C T V X ∧ a.1 ⊆ C.erase X := by
    intro a ha
    have s : a.1 ⊆ columnBase C T V X := by
      intro e he
      obtain ⟨ef,he⟩ := mem_erase.mp ((hq.1 _ ha).1 he)
      obtain ⟨ev,he⟩ := mem_erase.mp he
      obtain ⟨et,he⟩ := mem_erase.mp he
      obtain ⟨ex,ec⟩ := mem_erase.mp ((mem_insert.mp he).resolve_left ef)
      exact mem_erase.mpr ⟨ex,mem_erase.mpr ⟨ev,mem_erase.mpr ⟨et,ec⟩⟩⟩
    exact ⟨s,fun _ h => mem_erase.mpr ⟨(mem_erase.mp (s h)).1,
      mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (s h)))⟩⟩
  have load : ∀ x, deg ({X} : System α) x ≤ deg ({F} : System α) x := by
    intro x
    by_cases hx : x ∈ X
    · have xf : x ∈ F := mem_insert_of_mem hx
      simp [deg,filter_singleton,hx,xf]
    simp [deg,filter_singleton,hx]
  have agg : amount L Q ≤ amount C Q := by
    apply sum_le_sum
    intro a ha
    have comp := restore_degree (S := {X}) (R := {F}) (G := C.erase X) (a := a)
      (disjoint_singleton_left.mpr (notMem_erase _ _))
      (disjoint_singleton_left.mpr (fun h => fc (mem_of_mem_erase h))) load (kept a ha).2
    rw [singleton_union,singleton_union,insert_erase xc] at comp
    exact comp
  exact ⟨Q,⟨fun a ha => ⟨(kept a ha).1,(kept a ha).2.trans (erase_subset _ _),
    (hq.1 _ ha).2.2⟩,hq.2⟩,by unfold gap excess at le ⊢;omega⟩

end JSP621.Score.ColumnBill
