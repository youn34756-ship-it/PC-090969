import BoundaryTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def radial (x y : ℝ → ℝ) (t : ℝ) := y t/Real.sqrt (x t^2+y t^2)

theorem radialDerivative {x y : ℝ → ℝ} {a b t : ℝ} (hx : HasDerivAt x a t)
    (hy : HasDerivAt y b t) (p : 0<x t^2+y t^2) :
    HasDerivAt (radial x y) (x t*(x t*b-y t*a)/(Real.sqrt (x t^2+y t^2))^3) t := by
  have u := Real.sqrt_pos.mpr p
  have v := Real.sq_sqrt p.le
  have j := hy.div (((hx.pow 2).add (hy.pow 2)).sqrt p.ne') u.ne'
  convert j using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  linear_combination -b*v

theorem radialConstant {x y : ℝ → ℝ} (p : ∀ t∈Twice, 0<x t^2+y t^2)
    (u : Repeats x) (v : Repeats y)
    (h : ∀ t∈Twice, ∃ a b, HasDerivAt x a t ∧ HasDerivAt y b t ∧
      x t≤0 ∧ 0≤x t*b-y t*a) {s : ℝ} (i : s∈Twice) (e : x s=0) :
    ∀ t∈Twice, x t=0 := by
  have d (t) (j : t∈Twice) : ∃ r, HasDerivAt (radial x y) r t ∧ r≤0 := by
    obtain ⟨a,b,f,g,n,m⟩ := h t j
    exact ⟨_,radialDerivative f g (p t j),
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg n m) (by positivity)⟩
  have k := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1)
    (f:=radial x y) (fun t j => (d t j).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t j => (d t (interior_subset j)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t j => (d t (interior_subset j)).choose_spec.1.deriv.le.trans
      (d t (interior_subset j)).choose_spec.2)
  have z : (0:ℝ)∈Once := left_mem_Icc.mpr (by norm_num)
  have w : (1/2:ℝ)∈Once := right_mem_Icc.mpr (by norm_num)
  have r : Repeats (radial x y) := fun a b => by simp only [radial,u a b,v a b]
  have f : radial x y 1=radial x y 0 := by
    simpa only [show (1:ℝ)/2+1/2=1 by norm_num,zero_add] using (r _ w).trans
      (show radial x y (1/2)=radial x y 0 by simpa using r _ z)
  have g (t) (j : t∈Twice) : radial x y t=radial x y 0 :=
    le_antisymm (k (oneTurn z) j j.1)
      (f.ge.trans (k j (right_mem_Icc.mpr zero_le_one) j.2))
  have a (t) (j : t∈Twice) : radial x y t^2=y t^2/(x t^2+y t^2) := by
    rw [radial,div_pow,Real.sq_sqrt (p t j).le]
  have m : radial x y s^2=1 := by
    rw [a _ i,div_eq_iff (p s i).ne',e];ring
  intro t j
  rw [g _ i,←g _ j,a t j,div_eq_iff (p t j).ne'] at m
  nlinarith

#print axioms radialDerivative
#print axioms radialConstant
end Rhombus
