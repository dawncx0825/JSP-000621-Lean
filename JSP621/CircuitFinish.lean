module
public import JSP621.PortPair
public import JSP621.PortSelection
public import JSP621.ExpandFinish
public import JSP621.CopyClass

/-! With the smaller-system joint prescription lemma, a circuit
cannot be the only obstruction. Both branches use ordinary systems.
The available case keeps two different port labels and controls the
discarded edges by matching inside the critical port deletion. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G C : System α} {T : Finset α}

theorem Circuit.excluded (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) : False := by
  have sz : size (insert T G) < size H := by have := a.small;omega
  have shell := c.shell_of_joint a f q first j rob
  obtain ⟨r,s,t,u,v,cut,same⟩ := shell.select
  have cl := c.essential a f q cut.rc
  have dx := shell.cubic _ cut.rc
  have host := a.host first rob cl
  have none := j.no_boundary first cl ((size_sub (del_subset _ _)).trans sz.le)
  have lost := (host.clean_of_no_boundary (verts_mono c.sub cut.rc) dx none).2.2.1
  obtain ⟨_,_,cj,dj,val⟩ := c.compatible a f q first j rob cut.rc dx
  by_cases p : feasible (outside (insert T G) C) u
  · have both := same.mp p
    have lo := cut.available_lower first sz cl cj val lost p both
    have hi := cut.available_upper first sz cl a.crit a.co rob cj dj p both
      (cut.available_cost cl cj p)
    omega
  exact cut.unavailable_false first sz cl a.crit a.co rob cj dj val lost
    (c.exterior_lower a f q first j rob) p (mt same.mpr p) (cut.lower_cost cl cj)

theorem TerminalTriple.has_copy (a : TerminalTriple H G T) (first : FirstQ H)
    (j : Joint H) (rob : Robust (insert T G)) : ∃ A ⊆ insert T G, Copy A := by
  apply copy_of_bad
  rintro ⟨f,q⟩
  have bad : ¬ Sparse (insert T G) := fun s => a.obstruction ⟨⟨a.linear,f⟩,s,q⟩
  obtain ⟨C,c⟩ := exists_circuit bad
  exact c.excluded a f q first j rob

theorem FirstQ.copy_of_joint (first : FirstQ H) (j : Joint H) :
    ∃ G f l x y t, Terminal H G f l x y t ∧ Blank H ∧ value unitCost H = 2 ∧
    (∃ T ⊆ terminals f l x y, T.card = 3) ∧
    ∀ T ⊆ terminals f l x y, T.card = 3 → TerminalTriple H G T ∧ Robust (insert T G) ∧
      ∃ A ⊆ insert T G, Copy A := by
  have z := j.blank first
  have alt := first.two_cases
  rcases alt with pos|tab
  · obtain ⟨B,s,K,a,P,Q,D,u,_⟩ := pos
    exact (j.no_boundary first first.cl le_rfl ⟨B,s,K,a,P,Q,D,u⟩).elim
  obtain ⟨_,eq,_,_,G,f,l,x,y,t,a,_,_,_,n,_⟩ := tab
  refine ⟨G,f,l,x,y,t,a,z,eq,exists_subset_card_eq n,?_⟩
  intro T ts k
  have d := (a.insertion first z eq ts k).1
  have rob := a.robust_triple first z eq ts k
  exact ⟨d,rob,d.has_copy first j rob⟩

end JSP621.Score
