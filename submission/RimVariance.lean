import LipschitzRim

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {f : ℝ → ℝ} {x h B C : ℝ}

def fluctuation (f : ℝ → ℝ) (x h t : ℝ) := (f t-arcMean f x h)^2

theorem arcErrorBound (p : 0<h) (u : IntegrableOn f (arc x h))
    (v : IntegrableOn (fluctuation f x h) (arc x h))
    (e : (∫ t in arc x h, fluctuation f x h t) ≤ C*h^3) :
    arcError f x h ≤ ((C+1)/2)*h^2 := by
  let y := fun t => |f t-arcMean f x h|
  have a : IntegrableOn y (arc x h) := (u.sub (constArcInt _ _ _)).abs
  have b : (∫ t in arc x h, 2*h*y t) ≤ ∫ t in arc x h, fluctuation f x h t+h^2 := by
    apply integral_mono (a.const_mul _) (v.add (constArcInt _ _ _))
    intro t
    change 2*h*y t ≤ fluctuation f x h t+h^2
    have j := sq_nonneg (y t-h)
    unfold fluctuation y at *
    rw [sub_sq,sq_abs] at j
    linarith
  rw [integral_const_mul,integral_add v (constArcInt _ _ _),arcConst p] at b
  change (∫ t in arc x h, y t) ≤ _
  apply le_of_mul_le_mul_left _ p
  linarith

theorem arcGlobal (p : 0<h) (u : IntegrableOn f Rim) (e : (∫ t in Rim, |f t|)≤B)
    (i : 0≤x) (j : x+h≤1) : arcError f x h ≤ 2*B := by
  have d := arcSub i j
  have w : (∫ t in arc x h, |f t|) ≤ B := (setIntegral_mono_set u.abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall d)).trans e
  have q := abs_integral_le_integral_abs.trans w
  rw [arcIntegral p,abs_mul,abs_of_pos p] at q
  have v := u.mono_set d
  have t : arcError f x h ≤ ∫ t in arc x h, |f t|+|arcMean f x h| := by
    apply integral_mono (v.sub (constArcInt _ _ (arcMean f x h))).abs
      (v.abs.add (constArcInt _ _ |arcMean f x h|))
    exact fun z => abs_sub _ _
  rw [integral_add v.abs (constArcInt _ _ _),arcConst p] at t
  linarith

#print axioms arcErrorBound
#print axioms arcGlobal
end Rhombus
