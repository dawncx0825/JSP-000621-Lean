module
public import JSP621.ColumnSum
public import JSP621.ColumnInitial
public import JSP621.ColumnTriple
public import JSP621.ColumnFull
public import JSP621.ColumnNoCut

/-! Applying the common estimate first to the upper row, then to
shortening an exterior edge, and finally to the inserted triple. -/
@[expose] public section
namespace JSP621.Score.ColumnEdit
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five CleanColumn Merge
variable {α : Type*} [DecidableEq α] {H N A K C : System α} {g : ℕ → α}
  {X E e : Finset α} {i j k : ℕ} {x : α} {b : Occ α}
local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g
local notation "J" => del N {g i}
local notation "L" => Finset.erase T E
local notation "F" => (L \ K)
local notation "Q" => unpaid X (P j)
local notation "fee" => (charge F Q (E \ X))
local notation "S" => (outliers K V X)
local notation "M" => distinguished K V X


theorem exact_cost (d : CleanColumn N A g) (h : FiveHost H N A) :
    tau G + 3 = tau N := by
  by_contra ne
  obtain ⟨K,m,lo⟩ := d.initial_edit h ne
  have hi := m.estimate 0 1 0 (by simp) (by simp) (fun e => (m.kept.mp e rfl).elim)
  rw [m.emptyE rfl] at hi
  have pc := (d.single (d.sing 5 (by decide))).1
  by_cases vk : V ∈ K <;> simp [vk,unpaid,pc] at hi lo <;> omega

theorem short (d : CleanColumn N A g) (h : FiveHost H N A)
    (eq : tau G + 3 = tau N) : ∀ e ∈ B, (e ∩ ends N A g).card ≤ 1 := by
  by_contra bad
  obtain ⟨x,y,r,s,w,p4,p5,old⟩ := d.find_pair bad
  obtain ⟨K,m,n,lo⟩ := d.pair_edit h eq p4 p5 old
  have three := d.lin.card3 _ (mem_filter.mp old).1
  have two : ({x,y} : Finset α).card = 2 := by
    apply card_pair
    rintro rfl
    simp at three
    have := card_le_two (a:=x) (b:=w)
    omega
  let z := (((T).erase {x,y,w}) \ K).card
  have pay : ∀ a b c : ℕ, (Far K V {x,y} w → 1 ≤ a) →
      (Far K V {x,y} s → 1 ≤ b) → (separate K V {x,y} → 1 ≤ c) →
      1 + 2*z ≤ (z+a+b-1) + 2*c := by
    intro a b c wa sb sc
    apply m.pair_limit two three a b c _ _ (fun _ => sc) lo
    · intro u hu
      have uw : u = w := by simp at hu;tauto
      exact uw.symm ▸ wa
    intro u hu
    have us : u = s := by rw [p5] at hu;simp at hu;tauto
    exact us.symm ▸ sb
  have base := pay 1 1 1 (by simp) (by simp) (by simp)
  have force : 0 < z → separate K V {x,y} := by
    intro pos
    by_contra no
    have := pay 1 1 0 (by simp) (by simp) (by simp [no])
    omega
  have fs : z = 0 → separate K V {x,y} ∨ Far K V {x,y} s := by
    intro zero
    by_contra! no
    have := pay 1 0 0 (by simp) (by simp [no.2]) (by simp [no.1])
    omega
  have all : z = 2 → Far K V {x,y} r ∧ Far K V {x,y} s ∧ Far K V {x,y} w := by
    intro high
    refine ⟨?_,?_,?_⟩
    · by_contra no
      have use := n.pair_limit two three 1 0 1 (by simp) (by
        intro u hu
        have ur : u = r := by rw [p4] at hu;simp at hu;tauto
        subst u
        exact fun f => (no f).elim) (by simp) lo
      unfold z at high
      omega
    · by_contra no
      have := pay 1 0 1 (by simp) (by simp [no]) (by simp)
      omega
    by_contra no
    have := pay 0 1 1 (by simp [no]) (by simp) (by simp)
    omega
  exact d.no_cut h p4 p5 old m.sub (m.kept.mpr (by simp)) ⟨by change z ≤ 2;omega,force,fs,all⟩

theorem finish (m : ColumnEdit H N A g K X ∅ i j) (three : X.card = 3)
    (low : 6 * value unitCost K ≥ 18 + 12 * (((T) \ K).card : ℤ) +
      12 * (if V ∈ K then 0 else 1)) : False := by
  have d := m.col
  have h := m.host
  have kx := m.kept.mpr (ne_empty_iff_nonempty.mpr (card_pos.mp (by omega)))
  have ks := m.sub.trans (insert_subset_insert X (erase_subset _ _))
  have small := m.triple_limit three rfl 1 (by simp) low
  have sp : ((T) \ K).card = 1 → separate K V X := by
    intro one
    by_contra no
    have := m.triple_limit three rfl 0 (by simp [no]) low
    omega
  obtain ⟨ts,co⟩ := d.full h m.ext three ks kx (by omega) sp
  have sub : K ⊆ insert X G := ks
  have ck : comps K = {K} := by
    have only : ∀ C ∈ comps K, C = K := fun C hc =>
      co.eq_of_closed (isClosedIn_of_mem_comps hc) (nonempty_of_mem_comps hc)
    have all := biUnion_comps (show ∀ e ∈ K, e.Nonempty from fun _ => m.no_empty)
    obtain ⟨Z,hz,_⟩ := mem_biUnion.mp (show X ∈ (comps K).biUnion id by rw [all];exact kx)
    exact eq_singleton_iff_unique_mem.mpr ⟨only Z hz ▸ hz,only⟩
  have kc : K ∈ comps K := by rw [ck];simp
  have vk : V ∈ K := by
    by_contra nv
    have hi := m.total 0 0 (by simp) (by
      intro u hu
      exact ((mem_sdiff.mp hu).2 (m.full three (mem_sdiff.mp hu).1)).elim)
    have one : (distinguished K V X).card ≤ 1 :=
      (card_le_card (show distinguished K V X ⊆ comps K from sdiff_subset)).trans (by rw [ck];simp)
    rw [m.emptyE rfl] at hi
    simp [unpaid,three,sdiff_eq_empty_iff_subset.mpr ts,nv] at hi low
    omega
  have eq : K = insert X G := Subset.antisymm ks (insert_subset kx (insert_subset vk ts))
  have a0 := ts (d.marked_mem h (by decide : 0 ∈ ({0,3} : Finset ℕ)))
  have a3 := ts (d.marked_mem h (by decide : 3 ∈ ({0,3} : Finset ℕ)))
  have zero : ∀ x ∈ verts K,
      charge (((T).erase ∅) \ K) (unpaid X (P j)) (∅ \ X) x = 0 := by
    intro u _
    rw [m.emptyE rfl,sdiff_eq_empty_iff_subset.mpr ts]
    simp [charge,unpaid,three,deg]
  have bill := m.bill kc (fun no => no.2 kx) (k:=0) (by decide) (fun _ => ⟨a0,a3⟩)
  obtain ⟨Y,ys,yc,yz,dz,hi⟩ := m.saving kc a0 a3
  obtain ⟨a,va,sa,xa⟩ := bill.tie a0 kx three (by split at low <;> omega) zero
    ⟨Y,ys,yc,yz,dz,fun x hx => by simpa only [zero x (ys hx),Nat.add_zero] using hi x hx⟩
  have high : ∀ u ∈ X, 3 ≤ deg (insert X G) u := by
    intro u hu
    have := d.high_ends h (m.ext hu)
    unfold deg at *
    rw [filter_insert,ite_eq_left hu,card_insert_of_notMem (fun he => m.fresh (mem_filter.mp he).1)]
    omega
  rw [eq] at va sa
  exact d.no_intact h m.ext three (fun t => m.fresh (mem_insert_of_mem (d.exterior_sub t)))
    high (by decide : 0 ∈ ({0,3} : Finset ℕ)) va sa xa

theorem impossible (d : CleanColumn N A g) (h : FiveHost H N A)
    (deg4 : ∀ x ∈ verts N, x ∉ verts A → deg N x ≤ 4) : False := by
  have eq := exact_cost d h
  obtain ⟨Y,ys,yc,_,cl⟩ := d.triple h deg4 (short d h eq)
  obtain ⟨K,i,j,m,low⟩ := d.triple_edit h eq ys yc cl
  exact finish m yc low

end JSP621.Score.ColumnEdit
