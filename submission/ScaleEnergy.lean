import Pressure

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open scoped ContDiff
variable {u : Point → ℝ} {x y z : Point} {a b d t : ℝ}


def Form.scale (A : Form) (t : ℝ) : Form := ⟨t*A.xx,t*A.xy,t*A.yy⟩

theorem Form.scaleNorm (A : Form) (p : 0≤t) :
    (A.scale t).nuclear=t*A.nuclear := by
  have h : (A.scale t).rad=t*A.rad := by
    simp only [scale,rad]
    rw [show (t*A.xx-t*A.yy)^2+4*(t*A.xy)^2 = t^2*((A.xx-A.yy)^2+4*A.xy^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p]
  rw [maxNorm,maxNorm,h,show (A.scale t).tr=t*A.tr by simp [tr,scale,mul_add],
    abs_mul,abs_of_nonneg p,mul_max_of_nonneg _ _ p]

theorem SmoothField.compressSecond (k : SmoothField u)
    (p : 0<a) (v w z : Point) :
    dir (dir (compress u a) v) w z=a^2*dir (dir u v) w (a • z) := by
  have h := (((k.dirField v).compressField p).gradient z).hasFDerivAt.const_mul a
  have q := congrArg (fun g : Point →L[ℝ] ℝ => g w) h.fderiv
  rw [k.compressGrad]
  change dir (fun x => a*compress (dir u v) a x) w z=_
  change dir (fun x => a*compress (dir u v) a x) w z=
    a*dir (compress (dir u v) a) w z at q
  rw [q,(k.dirField v).compressGrad]
  ring

theorem SmoothField.compressHess (k : SmoothField u) (p : 0<a) (z : Point) :
    hess (compress u a) z=(hess u (a • z)).scale (a^2) := by
  simp only [hess,Form.scale,k.compressSecond p]

theorem SmoothField.compressEnergy (k : SmoothField u) (p : 0<a) :
    energy (compress u a)=energy u := by
  let f := fun x => (hess u x).nuclear
  have h : (fun z => (hess (compress u a) z).nuclear) =
      fun z => a^2*compress f a z := by
    funext z; rw [k.compressHess p,Form.scaleNorm _ (sq_nonneg _)]
    rfl
  rw [energy,h,integral_const_mul]
  change a^2*mass (compress f a)=mass f
  rw [massCompress p,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def fitsScale (u : Point → ℝ) (a : ℝ) :=
  ∀ z∈tsupport u, |z.1|+2*|z.2|<2*a

theorem SmoothField.shrink (k : SmoothField u) (p : 0<a) (i : fitsScale u a)
    (v : 0<mass u) : TestVelocity (compress u a) := by
  refine ⟨k.compressField p,?_,by rw [massCompress p];positivity⟩
  intro x h
  have q := tsupport_comp_subset_preimage u
    (show Continuous (fun z : Point => a • z) by fun_prop) h
  have e := i (a • x) q
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos p] at e
  change |x.1|+2*|x.2|<2
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [e]

theorem SmoothField.lowerBound (k : SmoothField u) (p : 0<a) (i : fitsScale u a) :
    pressure*mass u ≤ a^2*(5*energy u) := by
  rcases le_or_gt (mass u) 0 with v|v
  · exact (mul_nonpos_of_nonneg_of_nonpos pressureNonneg v).trans
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (energyNonneg _)))
  have h := (k.shrink p i v).compare
  rw [massCompress p,k.compressEnergy p] at h
  field_simp at h
  linarith only [h]

#print axioms Form.scaleNorm
#print axioms SmoothField.compressSecond
#print axioms SmoothField.compressHess
#print axioms SmoothField.compressEnergy
#print axioms SmoothField.shrink
#print axioms SmoothField.lowerBound
end Rhombus
