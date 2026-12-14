module
public import JSP621.FivePair

/-! A low-degree base edge beside an end edge forces two interior
vertices of degree two. Their common base edge separates any two
new incidences on them by linearity. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {D : System α} {b : Occ α} {V Q : Finset α} {q z w : α}

def linksAt (D : System α) (x y : α) : Prop := ∃ e ∈ D, x ∈ e ∧ y ∈ e
instance (D : System α) (x y : α) : Decidable (linksAt D x y) := by
  unfold linksAt
  infer_instance

def sidePoint (D : System α) (V Q : Finset α) (w u : α) : Prop :=
  u ∉ V ∧ u ∉ Q ∧ deg D u = 2 ∧ linksAt D u w ∧ ∃ i ∈ V, linksAt D u i
instance (D : System α) (V Q : Finset α) (w u : α) : Decidable (sidePoint D V Q w u) := by
  unfold sidePoint
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

private theorem table : ∀ k : Fin 3, ∀ V ∈ base k,
    (∀ i ∈ V, deg (base k) i ≤ 2) →
    (∀ i ∈ V, i ∈ interior ∧ 2 ≤ deg (base k) i) ∧
    ∀ Q ∈ base k, ∀ q ∈ Q, deg (base k) q ≤ 1 → (V ∩ Q).Nonempty →
      ∀ w ∈ Q, w ≠ q → w ∉ V →
      ∃ u ∈ interior, ∃ v ∈ interior, u ≠ v ∧ linksAt (base k) u v ∧
        sidePoint (base k) V Q w u ∧ sidePoint (base k) V Q w v := by
  decide +kernel

theorem low_row (vb : Valid D D b) (bv : V ∈ b.1)
    (low : ∀ i ∈ V, deg b.1 i ≤ 2) : ∀ i ∈ V, i ∈ b.2 ∧ 2 ≤ deg b.1 i := by
  obtain ⟨_,_,k,p,hp,he,hi⟩ := vb
  have d : Label (base k) b.1 p := ⟨hp.mono (by rw [show verts (base k) = ends ∪ interior
    from (incidence k).2.1]),he.symm⟩
  rw [← d.eq] at bv
  obtain ⟨e,be,rfl⟩ := mem_image.mp bv
  intro x hx
  obtain ⟨i,ie,rfl⟩ := mem_image.mp hx
  have bound := (table k e be (fun j je => (d.degree (mem_verts_of_mem be je)).le.trans
    (low _ (mem_image_of_mem _ je)))).1 _ ie
  exact ⟨hi.symm ▸ mem_image_of_mem p bound.1,
    bound.2.trans (d.degree (mem_verts_of_mem be ie)).le⟩

theorem two_sides (vb : Valid D D b) (bv : V ∈ b.1)
    (low : ∀ i ∈ V, deg b.1 i ≤ 2) (bq : Q ∈ b.1) (qQ : q ∈ Q) (leaf : deg b.1 q ≤ 1)
    (vz : z ∈ V) (qz : z ∈ Q) (wq : w ∈ Q) (ne : w ≠ q) (wv : w ∉ V) :
    ∃ u ∈ b.2, ∃ v ∈ b.2, u ≠ v ∧ linksAt b.1 u v ∧
      sidePoint b.1 V Q w u ∧ sidePoint b.1 V Q w v := by
  obtain ⟨_,_,k,p,hp,he,hi⟩ := vb
  have d : Label (base k) b.1 p := ⟨hp.mono (by rw [show verts (base k) = ends ∪ interior
    from (incidence k).2.1]),he.symm⟩
  rw [← d.eq] at bv bq
  obtain ⟨e,be,rfl⟩ := mem_image.mp bv
  obtain ⟨f,bf,rfl⟩ := mem_image.mp bq
  obtain ⟨r,rf,rfl⟩ := mem_image.mp qQ
  obtain ⟨s,sf,rfl⟩ := mem_image.mp wq
  obtain ⟨i,ie,rfl⟩ := mem_image.mp vz
  obtain ⟨j,jf,eq⟩ := mem_image.mp qz
  have ji := d.inj (mem_verts_of_mem bf jf) (mem_verts_of_mem be ie) eq
  obtain ⟨u,ui,v,vi,uv,contact,us,vs⟩ := (table k e be (fun j je =>
    (d.degree (mem_verts_of_mem be je)).le.trans (low _ (mem_image_of_mem _ je)))).2
    f bf r rf ((d.degree (mem_verts_of_mem bf rf)).le.trans leaf)
    ⟨i,mem_inter.mpr ⟨ie,ji ▸ jf⟩⟩ s sf (fun eq => ne (eq ▸ rfl))
    (fun h => wv (mem_image_of_mem _ h))
  have vert : ∀ x ∈ interior, x ∈ verts (base k) := by
    rw [show verts (base k) = ends ∪ interior from (incidence k).2.1]
    exact fun _ h => mem_union_right _ h
  have lift : ∀ {x y}, linksAt (base k) x y → linksAt b.1 (p x) (p y) := by
    rintro x y ⟨l,hl,hx,hy⟩
    exact ⟨_,d.edge hl,mem_image_of_mem p hx,mem_image_of_mem p hy⟩
  have side : ∀ x ∈ interior, sidePoint (base k) e f s x →
      sidePoint b.1 (e.image p) (f.image p) (p s) (p x) := by
    rintro x hx ⟨xe,xf,dx,xs,i,ie,xi⟩
    refine ⟨?_,?_,(d.degree (vert _ hx)).symm.trans dx,lift xs,
      p i,mem_image_of_mem _ ie,lift xi⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact xe (d.inj (mem_verts_of_mem be hi) (vert _ hx) eq ▸ hi)
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact xf (d.inj (mem_verts_of_mem bf hi) (vert _ hx) eq ▸ hi)
  rw [hi]
  exact ⟨p u,mem_image_of_mem _ ui,p v,mem_image_of_mem _ vi,fun eq =>
    uv (d.inj (vert _ ui) (vert _ vi) eq),lift contact,side _ ui us,side _ vi vs⟩

end JSP621.Score.Five
