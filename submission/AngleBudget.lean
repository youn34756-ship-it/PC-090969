import Widths

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


def angleCost (c : Curve) (θ r : ℝ) := c.d * kernelAngle (c.X r) (c.Y r) θ
def budget (c : Curve) (θ : ℝ) := ∫ r in Ioc (0:ℝ) (1/2), angleCost c θ r
abbrev angles := Ioc (0:ℝ) (π/2)

theorem absSum (x y : ℝ) : |x-y|+|x+y|=2*max |x| |y| := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    rcases le_total 0 y with p|p
    · rw [abs_of_nonneg p] at h ⊢
      rw [abs_of_nonpos (by linarith [(abs_le.mp h).2] : x-y≤0),
        abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0≤x+y)]
      ring
    rw [abs_of_nonpos p] at h ⊢
    rw [abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0≤x-y),
      abs_of_nonpos (by linarith [(abs_le.mp h).2] : x+y≤0)]
    ring
  rw [max_eq_left h]
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h ⊢
    rw [abs_of_nonneg (by linarith [(abs_le.mp h).2] : 0≤x-y),
      abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0≤x+y)]
    ring
  rw [abs_of_nonpos p] at h ⊢
  rw [abs_of_nonpos (by linarith [(abs_le.mp h).1] : x-y≤0),
    abs_of_nonpos (by linarith [(abs_le.mp h).2] : x+y≤0)]
  ring

theorem RimConvergence.costIdentity (l : RimConvergence R φ c)
    {θ : ℝ} (i : θ∈quadrant) (r : ℝ) :
    |vel c (cos θ) (sin θ) r|+|vel c (-cos θ) (sin θ) r|=2*angleCost c θ r := by
  obtain ⟨u,v⟩ := trigPos i
  rw [show vel c (cos θ) (sin θ) r = c.d*(c.X r*sin θ-c.Y r*cos θ) by unfold vel;ring,
    show vel c (-cos θ) (sin θ) r = c.d*(c.X r*sin θ+c.Y r*cos θ) by unfold vel;ring,
    abs_mul,abs_mul,←mul_add,absSum,abs_mul,abs_mul,abs_of_pos l.speedGood,
    abs_of_nonneg u,abs_of_nonneg v]
  unfold angleCost kernelAngle
  ring

theorem RimConvergence.budgetEq (l : RimConvergence R φ c)
    {θ : ℝ} (i : θ∈quadrant) :
    variation c (cos θ) (sin θ)/2+variation c (-cos θ) (sin θ)/2=budget c θ := by
  have e : (∫ r in (0:ℝ)..1/2, |vel c (cos θ) (sin θ) r|+|vel c (-cos θ) (sin θ) r|)
      = ∫ r in (0:ℝ)..1/2, 2*angleCost c θ r :=
    intervalIntegral.integral_congr (fun _ _ => l.costIdentity i _)
  rw [intervalIntegral.integral_add ((l.vCont _ _).abs.intervalIntegrable _ _)
    ((l.vCont _ _).abs.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at e
  unfold variation budget
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at e ⊢
  linarith

#print axioms absSum
#print axioms RimConvergence.costIdentity
#print axioms RimConvergence.budgetEq
end Rhombus
