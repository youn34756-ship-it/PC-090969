import SectionEstimates

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem RimConvergence.roundIntegral (l : RimConvergence R φ c)
    (u : 0≤s) (v : s≤plateRadius) (h : c.d/2=10*plateRadius-2*(5-π)*s) :
    innerVolume c ≤ 5*plateRadius^3/3-(5-π)*s^3/3 := by
  let f := fun x => 5*(plateRadius-x)^2
  let g := fun x => (5-π)*(s-x)^2
  have k : Continuous f := by unfold f;fun_prop
  have i : Continuous g := by unfold g;fun_prop
  have a := l.areaInt u
  have b : IntervalIntegrable (sectionArea c) volume s plateRadius :=
    (l.areaInt radiusPos.le).mono_set (by
      rw [uIcc_of_le v,uIcc_of_le radiusPos.le];exact Icc_subset_Icc u le_rfl)
  have j := intervalIntegral.integral_mono_on u a
    ((k.intervalIntegrable _ _).sub (i.intervalIntegrable _ _))
    (fun _ q => l.areaRound q.1 q.2 v h)
  have m := intervalIntegral.integral_mono_on v b (k.intervalIntegrable _ _)
    (fun _ q => l.areaWall (u.trans q.1))
  rw [intervalIntegral.integral_sub (k.intervalIntegrable _ _) (i.intervalIntegrable _ _)] at j
  have d := intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 s (μ:=volume))
    (k.intervalIntegrable _ plateRadius)
  rw [l.layerFull,←intervalIntegral.integral_add_adjacent_intervals a b,
    ←integrateQuadratic,←integrateQuadratic]
  unfold f g at j
  unfold f at m d
  linarith only [j,m,d]

theorem RimConvergence.distanceCost (l : RimConvergence R φ c) :
    63*innerVolume c < 10*(c.d/2) := by
  rcases le_or_gt (c.d/2) (2*π*plateRadius) with h|h
  · apply disk plateRadius _ _ π radiusSq (half_pos l.speedGood) h _ pi_pos
    rw [diskLength c]
    linarith only [mul_le_mul_of_nonneg_right l.diskIntegral
      (show 0≤24*π^2 by positivity)]
  rcases le_or_gt (10*plateRadius) (c.d/2) with h₁|h₁
  · have e := congrArg (fun x => plateRadius*x) radiusSq
    linarith only [h₁,e,l.wallIntegral,radiusPos]
  have p : 0<2*(5-π) := by linarith [pi_lt_four]
  let s := (10*plateRadius-c.d/2)/(2*(5-π))
  have i : 0≤s := div_nonneg (sub_pos.mpr h₁).le p.le
  have j : s≤plateRadius := (div_le_iff₀ p).mpr (by linarith)
  have e : c.d/2=10*plateRadius-2*(5-π)*s := by
    unfold s
    rw [mul_div_cancel₀ _ p.ne'];ring
  apply rounded plateRadius _ _ (5-π) (s/plateRadius) radiusSq radiusPos _ _
    (div_nonneg i radiusPos.le) (by linarith) (by linarith [pi_gt_d2])
  · rw [e]
    have r := radiusPos
    field_simp
    ring
  apply (l.roundIntegral i j e).trans
  have r := radiusPos
  exact le_of_eq (by field_simp)

theorem RimConvergence.noDistance (l : RimConvergence R φ c)
    (h : 10≤63*optimum) : ¬freeConstancy c := by
  intro p
  have w := l.distanceCost
  rw [l.distanceVolume p] at w
  linarith only [w,mul_le_mul_of_nonneg_right h (half_pos l.speedGood).le]

#print axioms RimConvergence.roundIntegral
#print axioms RimConvergence.distanceCost
#print axioms RimConvergence.noDistance
end Rhombus
