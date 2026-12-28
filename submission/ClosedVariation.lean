import Quarter

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem variationInterval {f v : ℝ → ℝ} (h : ∀ x, HasDerivAt f (v x) x) (k : Continuous v)
    (p : s≤t) : |f t-f s| ≤ ∫ x in s..t, |v x| := by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (k.intervalIntegrable _ _),intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p]
  exact abs_integral_le_integral_abs

theorem closedVariation {f v : ℝ → ℝ} (h : ∀ x, HasDerivAt f (v x) x) (k : Continuous v)
    (e : f (1/2)=f 0) (i : s∈Once) (j : t∈Once) :
    2*|f t-f s| ≤ ∫ x in (0:ℝ)..1/2, |v x| := by
  have d (x y) (m : x∈Once) (n : y∈Once) (u : x≤y) :
      2*|f y-f x| ≤ ∫ r in (0:ℝ)..1/2, |v r| := by
    have a := variationInterval h k m.1
    have b := variationInterval h k u
    have c₁ := variationInterval h k n.2
    rw [e,abs_sub_comm] at c₁
    have w := abs_sub_le (f y) (f 0) (f x)
    rw [abs_sub_comm (f 0) (f x)] at w
    have z := intervalIntegral.integral_add_adjacent_intervals
      (k.abs.intervalIntegrable 0 x (μ:=volume)) (k.abs.intervalIntegrable _ y)
    have q := intervalIntegral.integral_add_adjacent_intervals
      (k.abs.intervalIntegrable 0 y (μ:=volume)) (k.abs.intervalIntegrable _ (1/2))
    linarith
  rcases le_total s t with p|p
  · exact d s t i j p
  rw [abs_sub_comm]
  exact d t s j i p

def proj (a b : ℝ) (z : Point) := a*z.1+b*z.2
def vel (c : Curve) (a b r : ℝ) := a*(-(c.d*c.Y r))+b*(c.d*c.X r)
def variation (c : Curve) (a b : ℝ) := ∫ r in (0:ℝ)..1/2, |vel c a b r|

theorem RimConvergence.vCont (l : RimConvergence R φ c) (a b : ℝ) :
    Continuous (vel c a b) :=
  (continuous_const.mul (continuous_const.mul l.ry.2.1.choose_spec.continuous).neg).add
    (continuous_const.mul (continuous_const.mul l.rx.2.1.choose_spec.continuous))

theorem RimConvergence.projVariation (l : RimConvergence R φ c)
    (i : s∈Once) (j : t∈Once) (a b : ℝ) :
    2*|proj a b (c.z t)-proj a b (c.z s)|≤variation c a b := by
  apply closedVariation (f:=fun r => proj a b (c.z r)) _ (l.vCont a b) _ i j
  · intro r
    simpa only [vel,proj,pairing,sub_zero] using l.pairDerivative a b (0,0) r
  have e : c.z (1/2)=c.z 0 := by simpa using l.closed (t:=0) (left_mem_Icc.mpr (by norm_num))
  rw [e]

#print axioms variationInterval
#print axioms closedVariation
#print axioms RimConvergence.vCont
#print axioms RimConvergence.projVariation
end Rhombus
