module
public import JSP621.GridData
public import JSP621.FiveRank

/-! The rectangular arrangement has five exterior letters, each on
two or three arms. Any two distinct letters suffice to leave at most
three choices inside the copy. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {q : Fin 5 → α} {x : α} {i : ℕ} {e P T : Finset α}

def letters : ℕ → Finset (Fin 5)
  | 0 => {0,1}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {2,3}
  | 4 => {1,4}
  | _ => {2,4}

def heavy : Finset (Fin 5) := {1,2}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem grid_table : ∀ j k : Fin 5, j ≠ k → ∃ S ∈ seven.powerset,
    hitsAll S five ∧ S.card ≤ 3 ∧
      ∀ i ∈ rim, i ∈ S ∨ j ∈ letters i ∨ k ∈ letters i := by decide +kernel

private theorem grid_count : ∀ j : Fin 5, (∃ i ∈ rim, j ∈ letters i) ∧
    (rim.filter (j ∈ letters ·)).card = if j ∈ heavy then 3 else 2 := by decide +kernel

structure Rectangle (N A : System α) (g : ℕ → α) (q : Fin 5 → α) : Prop
    extends FiveFrame N A g where
  arms : doubles N A g = ∅
  coords : ∀ i ∈ rim, offPair N A g i = (letters i).image q
  full : Exterior.rank (del N (verts A)) (univ.image q) = 5

namespace Rectangle
local notation "B" => del N (verts A)
local notation "V" => verts A
local notation "U" => (verts N \ verts A)
local notation "E" => ((N \ B) \ A)
local notation "X" => (univ.image q)
variable (r : Rectangle N A g q)
include r

theorem sizeX : (X).card = 5 := by
  have lo := Exterior.rank_card (B) (X)
  rw [r.full] at lo
  have hi : (X).card ≤ 5 := card_image_le.trans (by decide)
  omega

theorem inject : Function.Injective q := by
  have sz : (X).card = (univ : Finset (Fin 5)).card := r.sizeX.trans (by decide)
  exact fun i j => card_image_iff.mp sz (mem_univ i) (mem_univ j)

theorem arm_member (hi : i ∈ rim) : {i} ∈ groups N A g := by
  rw [r.groups_eq,r.arms,complete]
  exact mem_union_right _ (mem_image_of_mem _ (by simpa using hi))

theorem exterior : X ⊆ U := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,ji⟩ := (grid_count j).1
  have m := mem_image_of_mem q ji
  rw [←r.coords _ hi] at m
  obtain ⟨_,dis,arm⟩ := r.single (r.arm_member hi)
  exact mem_sdiff.mpr ⟨mem_verts_of_mem (mem_sdiff.mp arm).1 (mem_insert_of_mem m),
    disjoint_left.mp dis m⟩

theorem arm_size : (E).card = 6 := by
  rw [r.group_count,r.groups_eq,r.arms]; decide

theorem arm_image : rim.image (armAt N A g) = E := by
  have sub : E ⊆ rim.image (armAt N A g) := by
    intro e he
    obtain ⟨i,hi⟩ := (group_iff.mp (r.part_of_arm he)).1
    obtain ⟨ir,ie⟩ := mem_filter.mp hi
    obtain ⟨he,ne⟩ := mem_sdiff.mp he
    exact mem_image.mpr ⟨i,ir,r.arm_eq ir (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,ne⟩) ie⟩
  exact (eq_of_subset_of_card_le sub (card_image_le.trans (by rw [r.arm_size];decide))).symm

theorem degree_out (xa : x ∉ V) :
    deg (N \ B) x = (rim.filter (fun i => x ∈ (letters i).image q)).card := by
  have inj : Set.InjOn (armAt N A g) ↑rim := card_image_iff.mp (by
    rw [r.arm_image,r.arm_size];decide)
  have eq : (N \ B).filter (x ∈ ·) =
      (rim.filter (fun i => x ∈ (letters i).image q)).image (armAt N A g) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,xe⟩ := mem_filter.mp he
      have em : e ∈ rim.image (armAt N A g) := by
        rw [r.arm_image]
        exact mem_sdiff.mpr ⟨he,fun h => xa (mem_verts_of_mem h xe)⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp em
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,rfl⟩
      rw [←r.coords _ hi]
      exact mem_sdiff.mpr ⟨xe,xa⟩
    intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hi,xi⟩ := mem_filter.mp hi
    rw [←r.coords _ hi] at xi
    have h := mem_image_of_mem (armAt N A g) hi
    rw [r.arm_image] at h
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp xi).1⟩
  rw [deg,eq,card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset _ _)))]

theorem degree_letter (j : Fin 5) :
    deg (N \ B) (q j) = if j ∈ heavy then 3 else 2 := by
  rw [r.degree_out (mem_sdiff.mp (r.exterior (mem_image_of_mem _ (mem_univ j)))).2]
  have iff : ∀ i, q j ∈ (letters i).image q ↔ j ∈ letters i := by
    intro i
    constructor
    · intro h
      obtain ⟨k,hk,eq⟩ := mem_image.mp h
      exact r.inject eq ▸ hk
    exact mem_image_of_mem q
  simp only [iff]
  exact (grid_count j).2

theorem few (deg4 : ∀ x ∈ verts N, x ∉ V → deg N x ≤ 4)
    (hx : x ∈ heavy.image q) : deg B x ≤ 1 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨v,n⟩ := mem_sdiff.mp (r.exterior (mem_image_of_mem _ (mem_univ j)))
  have lo := r.degree_letter j
  rw [ite_eq_left hj] at lo
  have := split_degree (del_subset N V) (q j)
  have := deg4 _ v n
  omega

theorem restore (xa : x ∉ V) (out : x ∉ heavy.image q) :
    deg (N \ B) x = if x ∈ X then 2 else 0 := by
  split
  · rename_i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [r.degree_letter,ite_eq_right (fun h => out (mem_image_of_mem q h))]
  rename_i no
  rw [r.degree_out xa]
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h =>
    no (image_mono q (subset_univ _) (mem_filter.mp h).2))

theorem covered (sp : P ⊆ X) (st : T ⊆ X) (dis : Disjoint P T)
    {Z : Finset α} (hit : IsTransversal (insert P (insert T B)) Z) :
    tau N ≤ Z.card + 3 := by
  obtain ⟨x,hx⟩ := hit _ (mem_insert_self _ _)
  obtain ⟨y,hy⟩ := hit _ (mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨xp,xz⟩ := mem_inter.mp hx
  obtain ⟨yt,yz⟩ := mem_inter.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sp xp)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (st yt)
  have ne : j ≠ k := fun h => disjoint_left.mp dis xp (h.symm ▸ yt)
  obtain ⟨S,_,s,n,all⟩ := grid_table j k ne
  have tr := r.extend s («U» := Z) (fun _ he => hit _ (mem_insert_of_mem (mem_insert_of_mem he)))
    (by
      rintro e he ⟨i,hi⟩
      obtain ⟨ir,ie⟩ := mem_filter.mp hi
      have sub : (letters i).image q ⊆ e := by
        rw [←r.coords _ ir,offPair,r.arm_eq ir he ie]
        exact sdiff_subset
      rcases all _ ir with is|ji|ki
      · exact Or.inl ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨ir,ie⟩,is⟩⟩
      · exact Or.inr ⟨_,mem_inter.mpr ⟨sub (mem_image_of_mem _ ji),xz⟩⟩
      exact Or.inr ⟨_,mem_inter.mpr ⟨sub (mem_image_of_mem _ ki),yz⟩⟩)
  exact ((tau_le_card tr).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_image_le.trans n) _)

end Rectangle
end JSP621.Score.FiveFrame
