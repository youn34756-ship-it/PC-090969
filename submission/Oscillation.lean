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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset
noncomputable section
namespace Rhombus


theorem exp_pair (x : ℝ) :
    x^2 ≤ Real.exp x+Real.exp (-x)-2 := by
  have low : (x/2)^2≤(Real.sinh (x/2))^2 := by
    rcases le_total 0 (x/2) with h|h
    · nlinarith [Real.self_le_sinh_iff.mpr h]
    · have k := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [Real.sinh_neg] at k
      nlinarith
  rw [Real.sinh_eq] at low
  have a : Real.exp x=Real.exp (x/2)*Real.exp (x/2) := by
    rw [← Real.exp_add]; ring_nf
  have b : Real.exp (-x)=Real.exp (-(x/2))*Real.exp (-(x/2)) := by
    rw [← Real.exp_add]; ring_nf
  have e : Real.exp (x/2)*Real.exp (-(x/2))=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith

theorem logarithm (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    (Real.log u-Real.log v)^2≤u/v+v/u-2 := by
  have h := exp_pair (Real.log u-Real.log v)
  rw [neg_sub,Real.exp_sub,Real.exp_sub,Real.exp_log hu,Real.exp_log hv] at h
  exact h

theorem spread {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s,∑ j ∈ s, (f i-f j)^2) =
      2*((s.card:ℝ)*(∑ i ∈ s, f i^2)-(∑ i ∈ s, f i)^2) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,
    nsmul_eq_mul]
  ring

theorem log_spread {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0<g i) :
    (s.card:ℝ)*(∑ i ∈ s, (Real.log (g i))^2)-(∑ i ∈ s, Real.log (g i))^2 ≤
      (∑ i ∈ s, g i)*(∑ i ∈ s, (g i)⁻¹)-(s.card:ℝ)^2 := by
  have h := sum_le_sum (s:=s) (fun i hi =>
    sum_le_sum (s:=s) (fun j hj => logarithm (g i) (g j) (hg i hi) (hg j hj)))
  rw [spread s (fun i => Real.log (g i))] at h
  simp only [div_eq_mul_inv,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,nsmul_eq_mul] at h
  linarith

#print axioms exp_pair
#print axioms logarithm
#print axioms spread
#print axioms log_spread
end Rhombus
