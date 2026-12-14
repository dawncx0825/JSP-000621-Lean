module
public import JSP621.TerminalDrop
public import JSP621.LocalLeaf

/-! In a value-three host the two-contact calculation works as soon
as deleting the interior restores the hereditary class. The two arms
can then be put back as edges through fresh vertices. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G N : System α} {T : Finset α}
  {x y t : α} {f l : Finset α} {k : Fin 3} {g : ℕ → α} {b : Occ α}

theorem put_arms (d : Leaf.Data G f l x y t) (cl : ClassQ G)
    (lin : IsL3 (insert f (insert l G))) : ClassQ (insert f (insert l G)) := by
  have nx : x ∉ verts G := fun h => disjoint_left.mp d.fresh h (by simp)
  have ny : y ∉ verts G := fun h => disjoint_left.mp d.fresh h (by simp)
  have xl : x ∉ l := by
    intro h
    have m : x ∈ l ∩ {t,x,y} := mem_inter.mpr ⟨h,by simp⟩
    rw [d.second,mem_singleton] at m
    exact d.xy m
  have fm : f ∈ insert f (insert l G) := mem_insert_self _ _
  have lm : l ∈ insert f (insert l G) := mem_insert_of_mem (mem_insert_self _ _)
  have cl' : ClassQ (insert l G) := by
    apply cl.add_leaf ny d.yl (lin.card3 _ lm)
    intro e he
    exact lin.linear _ (mem_insert_of_mem (mem_insert_of_mem he)) _ lm
      (fun eq => ny (mem_verts_of_mem he (eq.symm ▸ d.yl)))
  have nx' : x ∉ verts (insert l G) := by simp [verts_insert,xl,nx]
  apply cl'.add_leaf nx' d.xf (lin.card3 _ fm)
  intro e he
  exact lin.linear _ (mem_insert_of_mem he) _ fm
    (fun eq => nx' (mem_verts_of_mem he (eq.symm ▸ d.xf)))

theorem local_robust (h : FirstQ H) (co : Connected N) (cr : Critical N) (lin : IsL3 N)
    (sz : size N < size H) (val : value unitCost N = 3) (blank : Blank N)
    (vb : Valid N N b) (cl : ClassQ (del N b.2)) :
    3 ≤ (positions (N \ b.1) b.2).card := by
  have lt := blank.low vb
  by_contra! sm
  have eq : (positions (N \ b.1) b.2).card = 2 := by omega
  obtain ⟨_,hb,k,g,hg,he,hi⟩ := vb
  rw [he] at hb
  rw [hi] at cl
  rw [he,hi] at eq
  change (contacts N k g).card = 2 at eq
  have drop := cut_cost h co cr lin sz val hg hb cl (fun _ hv _ => blank.low hv)
  have hn := Leaf.Local.nonempty lin
  have hd : tau N = tau (del N (inside g)) + 4 := by
    obtain ⟨⟨e,x⟩,hmem⟩ := card_pos.mp (show 0 < (contacts N k g).card by omega)
    obtain ⟨he,hx⟩ := mem_sigma.mp hmem
    obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
    obtain ⟨R,hR,hit⟩ := three_after_erase (f := e) eq
      (mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨x,hxe,hxi⟩⟩)
    obtain ⟨U,hu,-⟩ := exists_tauSet cl.1.edges_nonempty
    have := restore_two (isTransversal_mono (subset_insert x U) hu.1) hit
      ⟨x, mem_inter.mpr ⟨hxe, mem_insert_self _ _⟩⟩
    have := card_insert_le x U
    have := hu.2
    omega
  obtain ⟨f,l,i,j,ar⟩ := two_arms_of_drop hn eq drop
  obtain ⟨t,_,d⟩ := Leaf.of_arms ar hg eq drop
  let M := Leaf.swap (del N (inside g)) f l (g i) (g j) t
  have ml : ClassQ M := by
    apply d.class_swap
    apply put_arms d cl
    rw [Leaf.delete_base ar hb]
    exact ⟨fun _ he => lin.card3 _ (mem_sdiff.mp he).1,
      fun _ he _ hf => lin.linear _ (mem_sdiff.mp he).1 _ (mem_sdiff.mp hf).1⟩
  have mlt : size M < size H := by
    obtain ⟨m,n⟩ := Leaf.comparison ar hg hb t
    unfold M size at *
    omega
  have ih : ∀ C ⊂ N, verts C ⊆ verts N \ inside g →
      Critical C → Connected C → Core unitCost N C := by
    intro C sc vc cc cd
    have sub : C ⊆ del N (inside g) := fun _ he => mem_filter.mpr ⟨sc.1 he,
      disjoint_left.mpr fun _ hm => (mem_sdiff.mp (vc (mem_verts_of_mem he hm))).2⟩
    exact (ClassRestriction sc.1).mpr ((ClassRestriction sub).mp
      (h.smaller _ cl ((size_sub (del_subset _ _)).trans_lt sz) C sub cc cd))
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical ml.1.edges_nonempty
  have kn := (ml.1.mono hk).edges_nonempty
  have keep := Leaf.Local.retain h lin co cr ih blank (by omega) ar hg hb d hd ml mlt K hk tk ck
  exact Leaf.Local.tab_present ar hb hg lin co cr d hd val.ge blank ih K hk tk ck keep
    (fun S hs _ => h.smaller _ ml mlt S ((isClosedIn_of_mem_comps hs).1.trans hk)
      (ck.component kn hs) (component_connected kn hs))

theorem Terminal.contacts (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (vb : Valid (insert T G) (insert T G) b)
    (cl : ClassQ (del (insert T G) b.2)) :
    3 ≤ (positions (insert T G \ b.1) b.2).card := by
  have q := a.triple h z eq (a.once h z) ts n
  exact local_robust h q.co q.crit q.linear (by have := q.small;omega)
    q.val (a.blank h z eq ts n) vb cl

end JSP621.Score
