import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Instances.Real.Lemmas
open Finset
noncomputable section
namespace Rhombus


-- Write the two positive matrices as [a,z;z,c] and [b,z;z,d].
-- This is a common coordinate frame diagonalizing their difference.
theorem overlap (a b c d z : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hu : z^2≤a*c) (hw : z^2≤b*d) :
    2*(a*b+c*d+2*z^2) ≤
      (a+b+c+d)*(a+b+c+d-(|a-b|+|c-d|)) := by
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]
    nlinarith [sq_nonneg a,sq_nonneg c]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]
    nlinarith [sq_nonneg a,sq_nonneg d]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]
    nlinarith [sq_nonneg b,sq_nonneg c]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]
    nlinarith [sq_nonneg b,sq_nonneg d]

theorem normal_error (x y : ℝ) : x^2/2-y^2≤(x+y)^2 := by
  nlinarith [sq_nonneg (x+2*y)]

theorem trace_error (a b z x y : ℝ) (ha : 0≤a) (hb : 0≤b) (hz : z^2≤a*b) :
    a*x^2+2*z*x*y+b*y^2≤(a+b)*(x^2+y^2) := by
  by_cases h : a=0
  · have e : z=0 := by nlinarith [sq_nonneg z]
    rw [e,h]
    nlinarith [mul_nonneg hb (sq_nonneg x)]
  have hp : 0<a := lt_of_le_of_ne ha (Ne.symm h)
  apply le_of_mul_le_mul_left _ hp
  linarith [sq_nonneg (a*y-z*x),mul_le_mul_of_nonneg_right hz (sq_nonneg x)]

theorem upper_loss (J V cost vol p h C gap : ℝ)
    (hp : 0≤p) (he : J=p*V)
    (hm : p*vol≤cost) (hv : V-C*h^2≤vol)
    (hs : cost+gap≤J+C*h^2) :
    gap≤(1+p)*C*h^2 := by
  linarith [mul_le_mul_of_nonneg_left hv hp]

theorem collar_transfer (h loss tr prod mass K c : ℝ)
    (hh : 0<h) (hd : 0≤loss) (ht : h*tr≤K) (hl : 2*prod≤tr*loss)
    (he : c*mass-h^2*tr≤h*prod) :
    2*c*mass≤K*loss+2*h^2*tr := by
  linarith [mul_le_mul_of_nonneg_right ht hd,mul_le_mul_of_nonneg_left hl hh.le]

theorem mixed_estimate {x y z h C : ℝ} (hy : 0≤y) (hc : 0≤C) (hp : 0<h)
    (hn : x≤C*h^2) (ht : y≤C*h) (hm : z^2≤x*y) :
    (z/h)^2 ≤ C^2*h := by
  rw [div_pow,div_le_iff₀ (by positivity : 0<h^2)]
  linarith [mul_le_mul hn ht hy (by positivity)]

theorem weak_derivative {z h : ℕ → ℝ} {C g : ℝ}
    (hz : Filter.Tendsto z Filter.atTop (nhds g))
    (hh : Filter.Tendsto h Filter.atTop (nhds 0))
    (b : ∀ n, (z n)^2≤C^2*h n) : g=0 := by
  have hg : g^2≤C^2*0 :=
    le_of_tendsto_of_tendsto (hz.pow 2) (hh.const_mul _) (Filter.Eventually.of_forall b)
  nlinarith [sq_nonneg g]

#print axioms overlap
#print axioms normal_error
#print axioms trace_error
#print axioms upper_loss
#print axioms collar_transfer
#print axioms mixed_estimate
#print axioms weak_derivative
end Rhombus
