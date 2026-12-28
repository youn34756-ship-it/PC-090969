import FoldIdentity

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


def Cap.all (v : Cap) := v.cells.flatMap Panel.walls

theorem Cap.locate (v : Cap) (h : e∈v.all) :
    e.a≠e.b ∧ v.u e.a=e.f.val e.a ∧ v.u e.b=e.f.val e.b ∧
    (∀ z∈v.base, v.u z≤e.f.val z) ∧ ∃ z∈v.base, side e.a e.b z<0 ∧ v.u z=e.f.val z := by
  obtain ⟨p,i,j⟩ := List.mem_flatMap.mp h
  have w := v.valid p i
  obtain ⟨q,m,n⟩ := w.polygon.vertices e j
  obtain ⟨x,k⟩ := w.polygon.full
  rw [w.same e j]
  exact ⟨q,w.eq m,w.eq n,fun _ u => v.upper i u,x,w.within (interior_subset k),
    w.polygon.strictSide j k,w.eq (interior_subset k)⟩

theorem Cap.hingeSign (v : Cap) {h : Hinge} (j : h∈v.folds) :
    h.cost=h.left.flux+h.other.flux := by
  have k (e : Face) (a : e∈h.sides) : e∈v.all :=
    v.incidence.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨h,j,a⟩))
  obtain ⟨i,b,c,_,z,w,d,g⟩ := v.locate (k h.left (by simp [Hinge.sides]))
  obtain ⟨_,l,m,u,_⟩ := v.locate (k h.other (by simp [Hinge.sides]))
  have a := h.left.linearJump h.right (b.symm.trans m) (c.symm.trans l) z
  have q : h.left.f.val z-h.right.val z≤0 := sub_nonpos.mpr (g.ge.trans (u z w))
  have p : 0≤h.left.jumpFlux h.right.grad :=
    nonneg_of_mul_nonpos_left (a.ge.trans (mul_nonpos_of_nonneg_of_nonpos
      (positiveLength i).le q)) d
  rw [Hinge.cost,Face.absoluteFlux i,abs_of_nonneg p]
  simp only [Face.jumpFlux,Face.flux,Hinge.other]
  ring

theorem Cap.edgeSign (v : Cap) (j : e∈v.rim) :
    e.flux<0 ∧ ∀ z, 0<v.u z → e.sqLen*v.u z≤e.flux*side e.a e.b z := by
  obtain ⟨i,b,c,u,_⟩ := v.locate (e:=e)
    (v.incidence.mem_iff.mpr (List.mem_append_right _ j))
  obtain ⟨a,d⟩ := v.rimZero j
  have k (z) (h : 0<v.u z) : z∈v.base :=
    Classical.byContradiction fun r => h.ne' (v.outside z r)
  have q (z) (h : 0<v.u z) : e.sqLen*v.u z≤e.flux*side e.a e.b z := by
    rw [←Face.rimLinear (b.symm.trans a) (c.symm.trans d)]
    exact mul_le_mul_of_nonneg_left (u z (k z h)) (positiveLength i).le
  obtain ⟨z,r⟩ := v.nonzero
  have t := (v.nonneg z).lt_of_ne (Ne.symm r)
  exact ⟨neg_of_mul_pos_left ((mul_pos (positiveLength i) t).trans_le (q z t))
    (k z t e j),q⟩

theorem Cap.edgePrice (v : Cap) (j : e∈v.rim) : e.outerCost= -e.flux := by
  rw [Face.outerCost,Face.absoluteFlux (v.polygon.vertices e j).1]
  simp only [Face.jumpFlux,Prod.fst_zero,Prod.snd_zero,sub_zero]
  exact abs_of_neg (v.edgeSign j).1

#print axioms Cap.locate
#print axioms Cap.hingeSign
#print axioms Cap.edgeSign
#print axioms Cap.edgePrice
end Rhombus
