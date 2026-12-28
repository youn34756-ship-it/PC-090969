import SegmentMean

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
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

theorem alongCompact (k : HasCompactSupport u) (w : Point) :
    HasCompactSupport (along w u) := by
  let S := (fun p : Point × ℝ => p.1-p.2 • w) '' (tsupport u ×ˢ Twice)
  have i : IsCompact S := (IsCompact.prod k isCompact_Icc).image (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact i
  intro x e
  by_contra n
  apply e
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t j
  exact image_eq_zero_of_notMem_tsupport (fun m => n
    ⟨(x+t • w,t),⟨m,j⟩,add_sub_cancel_right _ _⟩)

theorem SmoothField.alongField (k : SmoothField u) (w : Point) : SmoothField (along w u) :=
  ⟨alongSmooth k.diff k.compact w,alongCompact k.compact w⟩

theorem SmoothField.sweepField (k : SmoothField u) (w : Point) : SmoothField (sweep w u) := by
  have i := k.alongField w
  have j := k.alongField (-w)
  exact ⟨(i.diff.add j.diff).div_const _,(i.compact.add j.compact).comp_left
    (g:=fun t : ℝ => t/2) (by simp)⟩

theorem SmoothField.alongDir (k : SmoothField u) (w v : Point) :
    dir (along w u) v=along w (dir u v) := by
  ext x
  unfold dir
  rw [(alongDer k.diff k.compact x w).fderiv,along,ContinuousLinearMap.integral_apply
    (alongInt (k.diff.continuous_fderiv (by simp)) x w)]
  rfl

theorem SmoothField.sweepDir (k : SmoothField u) (w v : Point) :
    dir (sweep w u) v=sweep w (dir u v) := by
  funext x
  have d := (((k.alongField w).gradient x).hasFDerivAt.add
    ((k.alongField (-w)).gradient x).hasFDerivAt).mul_const (2:ℝ)⁻¹
  have e := congrArg (fun g : Point →L[ℝ] ℝ => g v) d.fderiv
  unfold sweep
  rw [←k.alongDir w v,←k.alongDir (-w) v]
  simpa [dir,div_eq_mul_inv,mul_comm,mul_add,add_mul] using e

theorem sweepNonneg (p : ∀ x, 0≤u x) (w x : Point) : 0≤sweep w u x :=
  div_nonneg (add_nonneg (integral_nonneg fun _ => p _) (integral_nonneg fun _ => p _))
    (by norm_num)

#print axioms alongCompact
#print axioms SmoothField.alongField
#print axioms SmoothField.sweepField
#print axioms SmoothField.alongDir
#print axioms SmoothField.sweepDir
#print axioms sweepNonneg
end Rhombus
