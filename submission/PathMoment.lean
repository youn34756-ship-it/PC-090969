import SmoothSweep

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

def moment (w : Point) (j : ℕ) (f : Point → ℝ) (x : Point) :=
  ∫ t in Twice, (1-t)^j*f (x+t • w)

theorem momentZero (w : Point) (f : Point → ℝ) (x : Point) :
    moment w 0 f x=along w f x := by simp [moment,along]

theorem momentInt (i : Continuous f) (w x : Point) (j : ℕ) :
    IntegrableOn (fun t : ℝ => (1-t)^j*f (x+t • w)) Twice :=
  (show Continuous (fun t : ℝ => (1-t)^j*f (x+t • w)) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem momentCont (i : Continuous f) (w : Point) (j : ℕ) :
    Continuous (moment w j f) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

theorem momentStep (k : SmoothField u) (w x : Point) (j : ℕ) :
    moment w (j+1) (dir u w) x= -u x+(j+1:ℝ)*moment w j u x := by
  have d (t : ℝ) : HasDerivAt (fun a : ℝ => (1-a)^(j+1))
      (-(j+1:ℝ)*(1-t)^j) t := by
    convert (((hasDerivAt_id' t).const_sub 1).pow (j+1)) using 1
    simp;ring
  have n := (k.dirField w).diff.continuous
  have h := k.diff.continuous
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (by fun_prop) (by fun_prop) (fun t _ => d t)
    (fun t _ => k.lineDer x w t)
    ((show Continuous (fun t : ℝ => -(j+1:ℝ)*(1-t)^j) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => dir u w (x+t • w)) by fun_prop).intervalIntegrable _ _)
  simp only [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    sub_self,sub_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,one_pow,one_mul,zero_smul,add_zero,
    mul_assoc,integral_const_mul] at e
  unfold moment Twice
  simpa only [zero_sub,sub_neg_eq_add,neg_mul] using e

#print axioms momentZero
#print axioms momentInt
#print axioms momentCont
#print axioms momentStep
end Rhombus
