import BoundaryWork

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

def blur (u ψ : Point → ℝ) := convolution u ψ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem PlateFunction.supportBox (i : PlateFunction u) : HasCompactSupport u := by
  apply HasCompactSupport.of_support_subset_isCompact boxCompact
  intro z e
  exact plateBox (i.bound z ((i.pos z).lt_of_ne (Ne.symm e)))

theorem PlateFunction.blurField (i : PlateFunction u) (k : SmoothField ψ) :
    SmoothField (blur u ψ) :=
  ⟨k.compact.contDiff_convolution_right _ i.int.locallyIntegrable k.diff,
    i.supportBox.convolution _ k.compact⟩

theorem PlateFunction.blurMass (i : PlateFunction u) (k : SmoothField ψ) :
    mass (blur u ψ)=mass u*mass ψ :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) i.int k.int

theorem PlateFunction.blurDir (i : PlateFunction u) (k : SmoothField ψ) (v : Point) :
    dir (blur u ψ) v=blur u (dir ψ v) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  funext x
  have d := k.compact.hasFDerivAt_convolution_right L i.int.locallyIntegrable
    (k.diff.of_le (by simp)) x
  have e := (k.compact.fderiv ℝ).convolutionExists_right (L.precompR Point)
    i.int.locallyIntegrable (k.diff.continuous_fderiv (by simp)) x
  unfold dir blur
  rw [d.fderiv,convolution,ContinuousLinearMap.integral_apply e]
  rfl

def reflected (ψ : Point → ℝ) (x y : Point) := ψ (x-y)

theorem SmoothField.reflectField (k : SmoothField ψ) (x : Point) :
    SmoothField (reflected ψ x) :=
  ⟨k.diff.comp (show ContDiff ℝ ∞ (fun y : Point => x-y) by fun_prop),
    k.compact.comp_homeomorph (Homeomorph.subLeft x)⟩

theorem SmoothField.reflectDir (k : SmoothField ψ) (x v : Point) :
    dir (reflected ψ x) v=fun y => -dir ψ v (x-y) := by
  funext y
  have h := (k.gradient (x-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have e := congrArg (fun g : Point →L[ℝ] ℝ => g v) h.fderiv
  simp at e
  exact e

#print axioms PlateFunction.supportBox
#print axioms PlateFunction.blurField
#print axioms PlateFunction.blurMass
#print axioms PlateFunction.blurDir
#print axioms SmoothField.reflectField
#print axioms SmoothField.reflectDir
end Rhombus
