import ArcBounds

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h : ℝ} {X Y g : ℝ → ℝ}

theorem ArcFrame.young (r : ArcFrame x h X Y g) (a : ℝ) :
    2*a*devSize x h X Y g ≤ arcMean g x h -
      2*(arcMean X x h*tilt x h X g+arcMean Y x h*tilt x h Y g) +
      arcMean (reciprocal g) x h*(tilt x h X g^2+tilt x h Y g^2+2*a^2) := by
  let u := tilt x h X g
  let v := tilt x h Y g
  let c := u^2+v^2+2*a^2
  let q := taxicab (residual x h X g) (residual x h Y g)
  have t : IntegrableOn (fun s => X s*u+Y s*v) (arc x h) :=
    (r.xi.mul_const u).add (r.yi.mul_const v)
  have d : IntegrableOn (fun s => g s-2*(X s*u+Y s*v)) (arc x h) :=
    r.gi.sub (t.const_mul _)
  have l : (∫ s in arc x h, 2*a*q s) ≤ ∫ s in arc x h,
      g s-2*(X s*u+Y s*v)+reciprocal g s*c := by
    apply integral_mono_ae (r.centered.sizeInt.const_mul _) (d.add (r.bi.mul_const c))
    filter_upwards [r.gp,r.unit] with s p j
    change 2*a*(|X s-(g s)⁻¹*u|+|Y s-(g s)⁻¹*v|) ≤
      g s-2*(X s*u+Y s*v)+(g s)⁻¹*c
    unfold c
    linarith only [youngAxis p (X s) u a,youngAxis p (Y s) v a,congrArg (fun y => g s*y) j]
  rw [integral_const_mul,integral_add d (r.bi.mul_const c),integral_sub r.gi (t.const_mul _),
    integral_const_mul,integral_add (r.xi.mul_const u) (r.yi.mul_const v),integral_mul_const,
    integral_mul_const,integral_mul_const,arcIntegral r.pos q,arcIntegral r.pos X,
    arcIntegral r.pos Y,arcIntegral r.pos g,arcIntegral r.pos (reciprocal g)] at l
  apply le_of_mul_le_mul_left _ r.pos
  unfold devSize
  unfold q c u v at l
  linarith only [l]

theorem ArcFrame.absorbSize (r : ArcFrame x h X Y g) :
    devSize x h X Y g^2 ≤ 2*defect x h X Y g := by
  have l := r.young (devSize x h X Y g/(2*arcMean (reciprocal g) x h))
  unfold tilt at l
  have k := r.bp
  field_simp at l
  unfold defect
  linarith only [l]

#print axioms ArcFrame.young
#print axioms ArcFrame.absorbSize
end Rhombus
