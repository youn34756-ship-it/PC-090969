import SliceImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


abbrev quadrant := Icc (0:ℝ) (π/2)
def kernelAngle (x y θ : ℝ) := max (|x| *sin θ) (|y| *cos θ)

theorem trigPos {θ : ℝ} (h : θ∈quadrant) : 0≤sin θ ∧ 0≤cos θ :=
  ⟨sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos]),
    by rw [←sin_pi_div_two_sub];exact sin_nonneg_of_nonneg_of_le_pi (by linarith [h.2]) (by linarith [h.1,pi_pos])⟩

theorem turnAngle (u : x^2+y^2=1) :
    arccos |x|∈quadrant ∧ sin (arccos |x|)=|y| ∧ cos (arccos |x|)=|x| := by
  refine ⟨⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (abs_nonneg _)⟩,?_,
    cos_arccos (by linarith [abs_nonneg x]) (unitAxes u).1⟩
  rw [sin_arccos,sq_abs,show 1-x^2=y^2 by linarith,sqrt_sq_eq_abs]

theorem kernelIntegral (u : x^2+y^2=1) :
    (∫ θ in (0:ℝ)..π/2, kernelAngle x y θ)=1 := by
  let α := arccos |x|
  obtain ⟨d,v,w⟩ := turnAngle u
  change α∈quadrant at d
  change sin α=|y| at v
  change cos α=|x| at w
  have k : Continuous (kernelAngle x y) := by unfold kernelAngle;fun_prop
  have p : (∫ θ in (0:ℝ)..α, kernelAngle x y θ)=∫ θ in (0:ℝ)..α, |y| *cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.1]
    intro θ h
    have j := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.2) (by linarith [h.1,d.2,pi_pos])
    rw [sin_sub,v,w] at j
    exact max_eq_right (by linarith)
  have q : (∫ θ in α..π/2, kernelAngle x y θ)=∫ θ in α..π/2, |x| *sin θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.2]
    intro θ h
    have j := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.1) (by linarith [h.2,d.1,pi_pos])
    rw [sin_sub,v,w] at j
    exact max_eq_left (by linarith)
  rw [←intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 α)
    (k.intervalIntegrable _ (π/2)),p,q,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_cos,integral_sin,sin_zero,cos_pi_div_two,
    v,w,sub_zero,sub_zero,←sq,←sq,sq_abs,sq_abs,add_comm,u]

#print axioms trigPos
#print axioms turnAngle
#print axioms kernelIntegral
end Rhombus
