import SplitIntegral
import Distance

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {f W : ℝ → ℝ} {w d p H B : ℝ}


theorem Slices.diskBound (j : Slices f W w d p) (u : 0≤w) (h : p=2*π*s) :
    (∫ q in (0:ℝ)..w, f q) ≤ π*s^2 := by
  have m := j.comparison le_rfl u (zero_add w)
  rw [h] at m
  linarith only [m,mul_nonneg pi_pos.le (sq_nonneg (s-w))]

theorem Slices.wallBound (j : Slices f W w d p) (u : 0≤w) :
    (∫ q in (0:ℝ)..w, f q) ≤ 5*d^2 := by
  have m := j.comparison u le_rfl (add_zero w)
  have h := sq_nonneg (w-√5*d)
  linarith only [m,h,congrArg (fun a => a*d^2) sqrtFive]

def quad (H B : ℝ) := π*B^2+2*√5*B*H+H^2

theorem Slices.template (j : Slices f W w d p) (u : 0≤w)
    (i : 0≤H) (k : 0≤B) (e : 0<H+B)
    (r : B*p+2*√5*d*H=2*quad H B) :
    (∫ q in (0:ℝ)..w, f q) ≤ quad H B := by
  let v := w/(H+B)
  have t : 0≤v := div_nonneg u e.le
  have q := j.comparison (mul_nonneg t i) (mul_nonneg t k)
    (by rw [←mul_add];exact div_mul_cancel₀ _ e.ne')
  have g : 0≤quad H B := by unfold quad;positivity
  apply q.trans
  unfold quad at r g ⊢
  linarith only [mul_nonneg (sq_nonneg (1-v)) g,congrArg (fun a => v*a) r]

theorem Slices.roundBound (j : Slices f W w d p) (u : 0≤w)
    (m : 0<s) (n : s≤d) (h : p=10*d-2*(5-π)*s) :
    (∫ q in (0:ℝ)..w, f q) ≤ 5*d^2-(5-π)*s^2 := by
  have z := mul_nonneg fivePos.le (sub_nonneg.mpr n)
  have v : quad (√5*(d-s)) s=5*d^2-(5-π)*s^2 := by
    unfold quad
    linear_combination (2*s*(d-s)+(d-s)^2)*sqrtFive
  rw [←v]
  apply j.template u z m.le (add_pos_of_nonneg_of_pos z m)
  rw [v,h]
  linear_combination 2*d*(d-s)*sqrtFive

#print axioms Slices.diskBound
#print axioms Slices.wallBound
#print axioms Slices.template
#print axioms Slices.roundBound
end Rhombus
