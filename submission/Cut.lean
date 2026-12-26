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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset
noncomputable section
namespace Rhombus


theorem slack (p f b u w : ℝ) (hp : 0≤p) (hf : 0≤f) (hb : 0≤b) (hg : w≤u) :
    |p-f-b*(u-w)|≤p+f+b*(u-w) := by
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.mpr hg)]

theorem strip (S I q : ℝ) 
    (h : q*S/16*(S/2)≤I) : q*S^2≤32*I := by
  linarith

theorem cost (q m e l b V : ℝ) (hq : 0≤q) (hm : 0≤m) (hl : 0≤l)
    (he : e≤2*l*q) (h : q*m^2≤96*e*m) (hb : 0<b) (hv : V≤m*e/b) :
    V*b≤384*l^2*q := by
  rw [le_div_iff₀ hb] at hv
  by_cases hp : 0<q*m
  · have hc : m≤192*l := by
      apply le_of_mul_le_mul_right _ hp
      linarith [mul_le_mul_of_nonneg_right he hm]
    linarith [mul_le_mul_of_nonneg_left he hm,
      mul_le_mul_of_nonneg_right hc (show 0≤l*q by positivity)]
  · have : q*m=0 := le_antisymm (not_lt.mp hp) (by positivity)
    linarith [mul_le_mul_of_nonneg_left he hm,congrArg (fun t => t*l) this,
      show 0≤l^2*q by positivity]

theorem chord (A b V W q l η D S : ℝ) (hb : 0<b) (hs : 0<S)
    (hc : D≤1-l*A+l*η^2/b) (hv : W≤S*D) (h : (V-W)*b≤384*l^2*q) :
    S*l*((A*b-1)+(1-η^2)) ≤ 384*l^2*q+(S-V)*b := by
  have ha := mul_le_mul_of_nonneg_left hc hs.le
  have hz := mul_le_mul_of_nonneg_right (hv.trans ha) hb.le
  have eq : S*(1-l*A+l*η^2/b)*b=S*((1-l*A)*b+l*η^2) := by
    field_simp
  rw [eq] at hz
  linarith

theorem absorb (x y a q e : ℝ) (hx : 0≤x) (hy : q^2≤y)
    (h : x+y≤a*q+e) : x+y≤a^2+2*e := by
  nlinarith [sq_nonneg (a-q)]

theorem log_variance (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (h : (Real.log u-Real.log v)^2≤u/v+v/u-2) :
    (Real.log u-Real.log v)^2 * (u*v) ≤ (u-v)^2 := by
  have e := mul_le_mul_of_nonneg_right h (mul_pos hu hv).le
  have eq : (u/v+v/u-2)*(u*v)=(u-v)^2 := by field_simp; ring
  rwa [eq] at e

theorem halve (x y h : ℝ) (hh : 0≤h) (h₁ : (x-y)^2≤2*h^2) :
    |x-y|≤2*h := by rw [abs_le]; constructor <;> nlinarith

#print axioms slack
#print axioms strip
#print axioms cost
#print axioms chord
#print axioms absorb
#print axioms log_variance
#print axioms halve
end Rhombus
