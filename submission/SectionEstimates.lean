import LayerIntegral

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem RimConvergence.areaDisk (l : RimConvergence R φ c) (p : 0≤t) :
    sectionArea c t ≤ π*(radiusDisk c-t)^2 := by
  rcases (levelCore c t).eq_empty_or_nonempty with e|e
  · rw [sectionArea,e,measureReal_empty];positivity
  obtain ⟨f,W,w,u,j,d⟩ := l.slices p e
  rw [sectionArea,d]
  exact j.diskBound u (by linarith only [diskLength c])

theorem RimConvergence.areaWall (l : RimConvergence R φ c) (p : 0≤t) :
    sectionArea c t ≤ 5*(plateRadius-t)^2 := by
  rcases (levelCore c t).eq_empty_or_nonempty with e|e
  · rw [sectionArea,e,measureReal_empty];positivity
  obtain ⟨f,W,w,u,j,d⟩ := l.slices p e
  rw [sectionArea,d]
  exact j.wallBound u

theorem RimConvergence.areaRound (l : RimConvergence R φ c) (p : 0≤t)
    (q : t≤s) (n : s≤plateRadius) (h : c.d/2=10*plateRadius-2*(5-π)*s) :
    sectionArea c t ≤ 5*(plateRadius-t)^2-(5-π)*(s-t)^2 := by
  rcases q.eq_or_lt with rfl|k
  · simpa only [sub_self,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using l.areaWall p
  rcases (levelCore c t).eq_empty_or_nonempty with e|e
  · rw [sectionArea,e,measureReal_empty]
    have v := pow_le_pow_left₀ (sub_pos.mpr k).le (sub_le_sub_right n t) 2
    linarith only [v,mul_nonneg pi_pos.le (sq_nonneg (s-t))]
  obtain ⟨f,W,w,u,j,d⟩ := l.slices p e
  rw [sectionArea,d]
  exact j.roundBound u (sub_pos.mpr k) (by linarith) (by linarith)

theorem RimConvergence.diskIntegral (l : RimConvergence R φ c) :
    innerVolume c ≤ π*(radiusDisk c)^3/3 := by
  rw [l.layerDisk,←integrateQuadratic]
  exact intervalIntegral.integral_mono_on l.diskPos.le (l.areaInt l.diskPos.le)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ h => l.areaDisk h.1)

theorem RimConvergence.wallIntegral (l : RimConvergence R φ c) :
    innerVolume c ≤ 5*plateRadius^3/3 := by
  rw [l.layerFull,←integrateQuadratic]
  exact intervalIntegral.integral_mono_on radiusPos.le (l.areaInt radiusPos.le)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ h => l.areaWall h.1)

#print axioms RimConvergence.areaDisk
#print axioms RimConvergence.areaWall
#print axioms RimConvergence.areaRound
#print axioms RimConvergence.diskIntegral
#print axioms RimConvergence.wallIntegral
end Rhombus
