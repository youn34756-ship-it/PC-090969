import RimCompact

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {f g : ℝ → ℝ} {x h : ℝ}

theorem constArcInt (x h c : ℝ) : IntegrableOn (fun _ => c) (arc x h) :=
  integrableOn_const (by simp [arc,Real.volume_Ioc])

theorem meanDiff (p : 0<h) (a : IntegrableOn f (arc x h)) (b : IntegrableOn g (arc x h)) :
    h*|arcMean f x h-arcMean g x h| ≤ ∫ t in arc x h, |f t-g t| := by
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p,mul_sub,←arcIntegral p,←arcIntegral p,←integral_sub a b]
  exact abs_integral_le_integral_abs

theorem arcCompare (p : 0<h) (a : IntegrableOn f (arc x h)) (b : IntegrableOn g (arc x h)) :
    arcError g x h ≤ 2*(∫ t in arc x h, |f t-g t|)+arcError f x h := by
  let u := arcMean f x h
  let v := arcMean g x h
  have t : IntegrableOn (fun z => |f z-g z|) (arc x h) := (a.sub b).abs
  have w : IntegrableOn (fun z => |f z-u|) (arc x h) := (a.sub (constArcInt x h u)).abs
  have r : IntegrableOn (fun z => |f z-g z|+|f z-u|) (arc x h) := t.add w
  have s := constArcInt x h |u-v|
  have d : (∫ z in arc x h, |g z-v|) ≤ ∫ z in arc x h, |f z-g z|+|f z-u|+|u-v| := by
    apply integral_mono (b.sub (constArcInt x h v)).abs (r.add s)
    intro z
    change |g z-v| ≤ |f z-g z|+|f z-u|+|u-v|
    rw [abs_sub_comm (f z) (g z)]
    exact (abs_sub_le _ u _).trans (add_le_add (abs_sub_le _ (f z) _) le_rfl)
  rw [integral_add r s,integral_add t w,arcConst p] at d
  unfold arcError
  unfold u v at d
  linarith only [d,meanDiff p a b]

variable {F : ℕ → ℝ → ℝ} {B C : ℝ} {φ : ℕ → ℕ}

theorem ArcControl.transfer (c : ArcControl F B C) (r : RimLimit F φ g)
    (p : 0<h) (i : 0≤x) (j : x+h≤1) : arcError g x h ≤ C*h^2 := by
  have t := (r.2.2.1.const_mul 2).add_const (C*h^2)
  rw [mul_zero,zero_add] at t
  apply ge_of_tendsto t
  filter_upwards [r.1.tendsto_atTop.eventually (c.osc h p)] with n a
  have z := arcSub i j
  have d := setIntegral_mono_set ((c.ints (φ n)).sub r.2.1).abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall z)
  exact (arcCompare p ((c.ints (φ n)).mono_set z) (r.2.1.mono_set z)).trans
    (add_le_add (mul_le_mul_of_nonneg_left d (by norm_num)) (a x i j))

#print axioms constArcInt
#print axioms meanDiff
#print axioms arcCompare
#print axioms ArcControl.transfer
end Rhombus
