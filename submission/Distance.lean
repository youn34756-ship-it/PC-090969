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

open Finset
noncomputable section
namespace Rhombus


def cross (x y u v : ℝ) := x*v-y*u
def edgeCost (x y u v : ℝ) := ((x-u)^2+(y-v)^2)/cross x y u v

theorem witness :
    60*(edgeCost 35 0 33 6 + edgeCost 33 6 28 11 + edgeCost 28 11 0 25) <
      63*((cross 35 0 33 6 + cross 33 6 28 11 + cross 28 11 0 25)/625) := by
  norm_num [edgeCost,cross]

theorem turns : 0 < cross (-2) 6 (-5) 5 ∧ 0 < cross (-5) 5 (-28) 14 := by
  norm_num [cross]

theorem cubic (x : ℝ) (h : 0≤x) : 75*x-63*x^3 ≤ 32 := by
  have v : 0 ≤ 63*(x-63/100)^2*(x+126/100) := by positivity
  linarith

theorem strict (x a : ℝ) (h : 0≤x) (ha : 0≤a) (hu : a≤186/100) :
    63*(5-a*x^3)<75*(5-a*x) := by
  linarith [mul_le_mul_of_nonneg_left (cubic x h) ha]

theorem rounded (r V p a x : ℝ)
    (hr : r^2=4/5) (hp : 0<r)
    (he : p=2*r*(5-a*x)) (hv : V≤r^3/3*(5-a*x^3))
    (h : 0≤x) (ha : 0≤a) (hu : a≤186/100) :
    63*V<10*p := by
  have cub : r^3=r*(4/5) := by linear_combination r*hr
  rw [cub] at hv
  linarith [mul_lt_mul_of_pos_left (strict x a h ha hu) hp]

theorem disk (r V p π : ℝ)
    (hr : r^2=4/5) (hp : 0<p) (hu : p≤2*π*r)
    (hv : V*(24*π^2)≤p^3) (hπ : 0<π) :
    63*V<10*p := by
  have hi : p^2≤(2*π*r)^2 := by nlinarith
  have hj : (2*π*r)^2=4*π^2*(4/5) := by linear_combination 4*π^2*hr
  apply lt_of_mul_lt_mul_right _ (show 0≤π^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hi hp.le,congrArg (fun t => t*p) hj,
    mul_pos hp (show 0<π^2 by positivity)]

theorem steiner (r s a π : ℝ) (ha : a=5-π) :
    5*(r-s)^2+10*(r-s)*s+π*s^2=5*r^2-a*s^2 ∧
    10*(r-s)+2*π*s=10*r-2*a*s := by
  rw [ha]
  constructor <;> ring

theorem inner_area (r s t a : ℝ) :
    5*((r-t)-(s-t))^2+10*((r-t)-(s-t))*(s-t)+(5-a)*(s-t)^2 =
      5*(r-t)^2-a*(s-t)^2 := by ring

theorem comparison (A B I : ℝ) (hb : 0<B)
    (hm : A*B ≤ I^2) (hi : 0≤I) (hu : I≤B) : A≤B := by
  apply le_of_mul_le_mul_right _ hb
  nlinarith


#print axioms witness
#print axioms turns
#print axioms cubic
#print axioms strict
#print axioms rounded
#print axioms disk
#print axioms steiner
#print axioms inner_area
#print axioms comparison
end Rhombus
