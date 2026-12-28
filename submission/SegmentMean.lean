import ComparisonResult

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g₀ : Point → E}

def along (w : Point) (g₀ : Point → E) (x : Point) :=
  ∫ t in Icc (0:ℝ) 1, g₀ (x+t • w)

def sweep (w : Point) (u : Point → ℝ) (x : Point) :=
  (along w u x+along (-w) u x)/2

omit [NormedSpace ℝ E] in
theorem alongInt (i : Continuous g₀) (x w : Point) :
    IntegrableOn (fun t : ℝ => g₀ (x+t • w)) Twice :=
  (i.comp (show Continuous (fun t : ℝ => x+t • w) by fun_prop)).continuousOn.integrableOn_compact
    isCompact_Icc

theorem alongCont (i : Continuous g₀) (w : Point) : Continuous (along w g₀) :=
  continuous_parametric_integral_of_continuous
    (f:=fun x t => g₀ (x+t • w)) (i.comp (continuous_fst.add
      (continuous_snd.smul continuous_const))) isCompact_Icc

theorem alongDer (i : ContDiff ℝ ∞ g₀) (j : HasCompactSupport g₀) (x w : Point) :
    HasFDerivAt (along w g₀) (along w (fderiv ℝ g₀) x) x := by
  have k := i.continuous_fderiv (by simp)
  obtain ⟨C,p⟩ := (j.fderiv ℝ).exists_bound_of_continuous k
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => g₀ (y+t • w)) (F':=fun y t => fderiv ℝ g₀ (y+t • w))
    (μ:=volume.restrict Twice) (bound:=fun _ => C) univ_mem
    (Eventually.of_forall fun y => (alongInt i.continuous y w).aestronglyMeasurable)
    (alongInt i.continuous x w) (alongInt k x w).aestronglyMeasurable
    (Eventually.of_forall fun t y _ => p _) (integrableOn_const (by simp [Twice]))
    (Eventually.of_forall fun t y _ =>
      ((i.differentiable (by simp) (y+t • w)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (t • w))))

theorem alongSmooth (i : ContDiff ℝ ∞ g₀) (j : HasCompactSupport g₀) (w : Point) :
    ContDiff ℝ ∞ (along w g₀) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero => simpa using alongCont i.continuous w
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,
      show fderiv ℝ (along w g₀)=along w (fderiv ℝ g₀) from funext fun x => (alongDer i j x w).fderiv]
    exact ⟨fun x => (alongDer i j x w).differentiableAt,by simp,
      ih (i.fderiv_right (by simp)) (j.fderiv ℝ)⟩

#print axioms alongInt
#print axioms alongCont
#print axioms alongDer
#print axioms alongSmooth
end Rhombus
