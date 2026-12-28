import SquareMean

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

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}

theorem sweepContinuous (i : Continuous u) (w : Point) : Continuous (sweep w u) :=
  ((alongCont i w).add (alongCont i (-w))).div_const _

theorem sweepRow (a : 0<h) (i : Continuous u) (x : Point) :
    2*h*sweep (row h) u x=∫ t in window1 x.1 h, u (t,x.2) := by
  rw [row,sweepAxis a i]
  simp only [ex,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero]
  simp only [show ∀ t : ℝ, x+(t,0)=(x.1+t,x.2) from fun t => by ext <;> simp]
  rw [intervalIntegral.integral_comp_add_left (fun t => u (t,x.2)),←sub_eq_add_neg,
    intervalIntegral.integral_of_le (by linarith),Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

theorem sweepCol (a : 0<h) (i : Continuous u) (x : Point) :
    2*h*sweep (col h) u x=∫ t in window1 x.2 h, u (x.1,t) := by
  rw [col,sweepAxis a i]
  simp only [ey,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero]
  simp only [show ∀ t : ℝ, x+(0,t)=(x.1,x.2+t) from fun t => by ext <;> simp]
  rw [intervalIntegral.integral_comp_add_left (fun t => u (x.1,t)),←sub_eq_add_neg,
    intervalIntegral.integral_of_le (by linarith),Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

theorem squareIntegral (a : 0<h) (i : Continuous u) (x : Point) :
    4*h^2*squareAvg h u x=∫ y in sqBox x h, u y := by
  have p : IntegrableOn u (sqBox x h) ((volume : Measure ℝ).prod volume) :=
    i.continuousOn.integrableOn_compact (sqBoxCompact x h)
  rw [show 4*h^2=2*h*(2*h) by ring,mul_assoc,squareAvg,
    sweepCol a (sweepContinuous i _),←integral_const_mul,sqBox,show (volume : Measure Point)=(volume : Measure ℝ).prod volume from rfl,setIntegral_prod u p,
    integral_integral_swap (f:=fun s t => u (s,t)) (by
      rw [Measure.prod_restrict]; exact p)]
  simp only [sweepRow a i]

theorem swapSweep (a : 0<h) (i : Continuous u) (x : Point) :
    squareAvg h u x=sweep (row h) (sweep (col h) u) x := by
  have p : IntegrableOn u (sqBox x h) ((volume : Measure ℝ).prod volume) :=
    i.continuousOn.integrableOn_compact (sqBoxCompact x h)
  apply mul_left_cancel₀ (by positivity : (4:ℝ)*h^2≠0)
  rw [squareIntegral a i,sqBox,show (volume : Measure Point)=(volume : Measure ℝ).prod volume from rfl,setIntegral_prod u p,show 4*h^2=2*h*(2*h) by ring,mul_assoc,
    sweepRow a (sweepContinuous i _),←integral_const_mul]
  simp only [sweepCol a i]

#print axioms sweepContinuous
#print axioms sweepRow
#print axioms sweepCol
#print axioms squareIntegral
#print axioms swapSweep
end Rhombus
