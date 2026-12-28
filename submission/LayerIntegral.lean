import DepthLayer

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem RimConvergence.areaInt (l : RimConvergence R φ c) {H : ℝ} (p : 0≤H) :
    IntervalIntegrable (sectionArea c) volume 0 H := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p,←integrable_indicator_iff measurableSet_Ioc,
    ←funext (l.verticalLayers H)]
  exact (l.layerInt H).integral_prod_left

theorem RimConvergence.layerCake (l : RimConvergence R φ c) {H : ℝ} (p : 0≤H)
    (h : ∀ z∈body c, depth c z≤H) :
    innerVolume c=∫ t in (0:ℝ)..H, sectionArea c t := by
  have e := integral_integral_swap
    (f:=fun t z => (layers c H).indicator (1 : ℝ × Point → ℝ) (t,z)) (l.layerInt H)
  simp only [l.verticalLayers,l.horizontalLayers h,integral_indicator measurableSet_Ioc,
    integral_indicator (bodyClosed c).measurableSet] at e
  rw [intervalIntegral.integral_of_le p]
  exact e.symm

theorem RimConvergence.atDepth (l : RimConvergence R φ c) (i : z∈body c) :
    z∈levelCore c (depth c z) := by
  rw [l.levelEq (l.depthNonneg i)]
  exact ⟨i,le_refl (depth c z)⟩

theorem RimConvergence.layerFull (l : RimConvergence R φ c) :
    innerVolume c=∫ t in (0:ℝ)..plateRadius, sectionArea c t :=
  l.layerCake radiusPos.le (fun z i => l.levelRange (l.depthNonneg i) ⟨z,l.atDepth i⟩)

def radiusDisk (c : Curve) := (c.d/2)/(2*π)

theorem RimConvergence.diskPos (l : RimConvergence R φ c) : 0<radiusDisk c :=
  div_pos (half_pos l.speedGood) (by positivity)

theorem diskLength (c : Curve) : c.d/2=2*π*radiusDisk c :=
  (mul_div_cancel₀ _ (by positivity : (2:ℝ)*π≠0)).symm

theorem RimConvergence.layerDisk (l : RimConvergence R φ c) :
    innerVolume c=∫ t in (0:ℝ)..radiusDisk c, sectionArea c t := by
  apply l.layerCake l.diskPos.le
  intro z i
  have h := l.minBudget (l.depthNonneg i) ⟨z,l.atDepth i⟩
  rw [diskLength c] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem integrateQuadratic (k b : ℝ) :
    (∫ x in (0:ℝ)..b, k*(b-x)^2)=k*b^3/3 := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x^2),integral_pow]
  norm_num
  ring

#print axioms RimConvergence.areaInt
#print axioms RimConvergence.layerCake
#print axioms RimConvergence.atDepth
#print axioms RimConvergence.layerFull
#print axioms RimConvergence.diskPos
#print axioms diskLength
#print axioms RimConvergence.layerDisk
#print axioms integrateQuadratic
end Rhombus
