import PlatePlanes

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h : ℝ} {V W b f : ℝ → ℝ}

structure Centered (x h : ℝ) (V W : ℝ → ℝ) : Prop where
  pos : 0<h
  xi : IntegrableOn V (arc x h)
  yi : IntegrableOn W (arc x h)
  xm : (∫ t in arc x h, V t)=0
  ym : (∫ t in arc x h, W t)=0

def taxicab (V W : ℝ → ℝ) (t : ℝ) := |V t|+|W t|

theorem Centered.sizeInt (r : Centered x h V W) :
    IntegrableOn (taxicab V W) (arc x h) := r.xi.abs.add r.yi.abs

theorem Centered.linear (r : Centered x h V W) (a b : ℝ) :
    IntegrableOn (fun t => V t*a+W t*b) (arc x h) ∧
      (∫ t in arc x h, V t*a+W t*b)=0 := by
  refine ⟨(r.xi.mul_const a).add (r.yi.mul_const b),?_⟩
  rw [integral_add (r.xi.mul_const a) (r.yi.mul_const b),integral_mul_const,
    integral_mul_const,r.xm,r.ym,zero_mul,zero_mul,zero_add]

theorem Centered.area (r : Centered x h V W) {E : Set Point} {o : Point}
    (j : E ⊆ plate) (m : MeasurableSet E) (i : IntegrableOn f (arc x h))
    (p : ∀ᵐ t ∂volume.restrict (arc x h), 0≤f t ∧ ∀ z ∈ E, pairing (V t) (W t) o z≤f t) :
    arcMean (taxicab V W) x h*volume.real E^2 ≤ 128*arcMean f x h*volume.real E := by
  let S := volume.real E
  let z := coordMoment E o
  obtain ⟨v,w⟩ := r.linear z.1 z.2
  have b : (∫ t in arc x h, taxicab V W t*S^2) ≤
      ∫ t in arc x h, 64*(S*(2*f t)-(V t*z.1+W t*z.2)) := by
    apply integral_mono_ae (r.sizeInt.mul_const (S^2))
      ((((i.const_mul 2).const_mul S).sub v).const_mul 64)
    filter_upwards [p] with t a
    exact cuttingPlane j m a.1 a.2
  rw [integral_mul_const,integral_const_mul,integral_sub ((i.const_mul 2).const_mul S) v,
    w,integral_const_mul,integral_const_mul,arcIntegral r.pos f,
    arcIntegral r.pos (taxicab V W)] at b
  apply le_of_mul_le_mul_left _ r.pos
  unfold S at b
  linarith

theorem Centered.slack (r : Centered x h V W)
    (i : IntegrableOn f (arc x h)) (k : IntegrableOn b (arc x h))
    (a c d : ℝ) (p : ∀ᵐ t ∂volume.restrict (arc x h), b t*d+(V t*a+W t*c)≤f t) :
    arcMean b x h*d ≤ arcMean f x h := by
  obtain ⟨u,v⟩ := r.linear a c
  have z := integral_mono_ae ((k.mul_const d).add u) i p
  change (∫ t in arc x h, b t*d+(V t*a+W t*c)) ≤ _ at z
  rw [integral_add (k.mul_const d) u,integral_mul_const,v,add_zero,
    arcIntegral r.pos b,arcIntegral r.pos f,mul_assoc] at z
  exact le_of_mul_le_mul_left z r.pos

#print axioms Centered.sizeInt
#print axioms Centered.linear
#print axioms Centered.area
#print axioms Centered.slack
end Rhombus
