module
public import JSP621.TerminalFBlock
public import JSP621.LowArm
public import JSP621.EssentialArm

/-!
Lemma 10 for terminal insertions. The exceptional F-center split is
handled before applying the one-component argument. For the surviving
two-link layout we peel two leaves, so ordinary induction suffices.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H N G : System α}
  {x y t v : α} {f l T e : Finset α}

theorem EssentialHost.no_missing (h : EssentialHost N v)
    (first : FirstQ H) (small : size N < size H) (ok : ClassQ (del N {v}))
    (dv : deg N v = 3) {k : Fin 3} {g : ℕ → α} (d : LowBase N (del N {v}) v k g)
    (miss : LowBase.Missing N (del N {v}) g) : False := by
  obtain ⟨i,j,a,b⟩ := d.arm dv miss
  let R := del (del N {v}) (Block.inside g)
  have add : ∀ {S : System α} {w : α} {r : Finset α}, ClassQ S → S ⊆ N →
      r ∈ N → w ∉ verts S → w ∈ r → ClassQ (insert r S) := by
    intro S w r cs sn rn ws wr
    refine cs.add_leaf ws wr (h.lin.card3 _ rn) ?_
    intro u us
    exact h.lin.linear u (sn us) r rn (fun eq => ws (mem_verts_of_mem us (eq.symm ▸ wr)))
  have cj : ClassQ (insert j R) :=
    add (ok.sub (del_subset _ _)) b.sub b.second b.fresh b.xj
  have na : a ∉ verts (insert j R) := by
    rw [verts_insert]
    exact fun mem => (mem_union.mp mem).elim b.aj b.newLeaf
  have ci := add cj (insert_subset b.second b.sub) b.first na b.af
  apply b.impossible_at h
  intro C sc cr co
  have lt := (size_sub b.subH).trans_lt small
  exact (ClassRestriction (sc.trans b.subH)).mpr
    ((ClassRestriction sc).mp (first.smaller _ ci lt C sc cr co))

theorem EssentialHost.no_connected_pair (h : EssentialHost N v)
    (first : FirstQ H) (small : size N < size H) (ok : ClassQ (del N {v}))
    (dv : deg N v = 3) (he : e ∈ N) (ve : v ∈ e)
    (off : ∀ z ∈ e, z ≠ v → deg N z = 2) (co : Connected (del N {v})) : False := by
  obtain ⟨k,g,d⟩ := h.near_base dv (mem_verts_of_mem he ve) (low_near h.lin he ve off) co
  have ej : e ∉ del N {v} := fun m => disjoint_left.mp (mem_filter.mp m).2 ve (mem_singleton_self _)
  have sub := del_subset N {v}
  have valid : Valid N (del N {v}) (Block.edges k g,Block.inside g) :=
    ⟨d.block.trans sub,d.block,k,g,d.inj,rfl,rfl⟩
  refine h.no_missing first small ok dv d ⟨e,mem_sdiff.mpr ⟨he,ej⟩,?_⟩
  apply disjoint_left.mpr
  intro y ye yi
  have ne : y ≠ v := fun eq => d.inside_not_x (eq ▸ yi)
  have s : del N {v} ⊆ N.erase e := fun t ht =>
    mem_erase.mpr ⟨fun eq => ej (eq ▸ ht),sub ht⟩
  have := (valid.degree yi).trans (E757.deg_mono s _)
  have := E757.deg_erase_add_one he ye
  have := off _ ye ne
  omega

theorem Terminal.no_essential_pair (a : Terminal H G f l x y t) (first : FirstQ H)
    (blank : Blank H) (eq : value unitCost H = 2)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (ok : ClassQ (del (insert T G) {v})) (dv : deg (insert T G) v = 3)
    (rob : Robust (insert T G)) (he : e ∈ insert T G) (ve : v ∈ e)
    (off : ∀ z ∈ e, z ≠ v → deg (insert T G) z = 2) : False := by
  have d := a.triple first blank eq (a.once first blank) ts n
  have h := d.host first rob ok
  have cr := (h.clean (mem_verts_of_mem he ve) dv (low_near d.linear he ve off)).1
  exact h.no_connected_pair first (by have := d.small;omega) ok dv he ve off
    (a.essential_pair_connected first blank eq ts n ok dv rob cr he ve off)

theorem Terminal.no_low_pair (a : Terminal H G f l x y t) (first : FirstQ H)
    (blank : Blank H) (eq : value unitCost H = 2)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (hv : v ∈ T) (dv : deg (insert T G) v = 3)
    (rob : Robust (insert T G)) (he : e ∈ insert T G) (ve : v ∈ e)
    (off : ∀ z ∈ e, z ≠ v → deg (insert T G) z = 2) : False :=
  a.no_essential_pair first blank eq ts n
    ((a.triple first blank eq (a.once first blank) ts n).erase hv) dv rob he ve off

end JSP621.Score
