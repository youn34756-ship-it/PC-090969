import InwardSlope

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

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}
variable {K : NNReal} {δ : ℝ}
variable {S : Set Point} {G : Point → Point} {a b₀ r : ℝ}

variable {L β : ℝ}
variable {D : NNReal}

variable {η ε : ℝ}

theorem secantEstimate {F F' F'' W : ℝ → ℝ} {g : ℝ}
    (d : ∀ x, HasDerivAt F (F' x) x) (d' : ∀ x, HasDerivAt F' (F'' x) x)
    (j : Continuous F'') (i : Continuous W) (p : ∀ x, 0≤W x)
    (k : ∀ x, -W x≤F'' x) (a : 0<η) (b : η<r)
    (u : η*(g-r^2)-η*r^2≤F η) (v : F (η/2)≤η/2*g+η*r^2) :
    r*g-F r≤6*r^3+r*∫ y in Icc (η/2) r, W y := by
  obtain ⟨s,h,e⟩ := exists_hasDerivAt_eq_slope F F' (half_lt_self a)
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  obtain ⟨t,m,n⟩ := exists_hasDerivAt_eq_slope F F' b
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  rw [eq_div_iff (by linarith)] at e n
  have r₁ : g-6*r^2≤F' s := by
    apply le_of_mul_le_mul_left _ a
    linarith
  have y := h.2.trans m.1
  have z := intervalIntegral.integral_mono_on (μ:=volume) y.le (i.neg.intervalIntegrable _ _)
    (j.intervalIntegrable _ _) (fun x _ => k x)
  simp only [Pi.neg_apply] at z
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d' x) (j.intervalIntegrable _ _)] at z
  have c := intervalIntegral.integral_mono_interval (μ:=volume) h.1.le y.le m.2.le
    (Eventually.of_forall fun x => p x) (i.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (h.1.trans (y.trans m.2)).le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at c
  have o : g-6*r^2-(∫ x in Icc (η/2) r, W x)≤F' t := by linarith
  linarith only [mul_le_mul_of_nonneg_right o (sub_nonneg.mpr b.le),u,n,
    mul_nonneg a.le (integral_nonneg (μ:=volume.restrict (Icc (η/2) r)) (f:=W) (fun x => p x)),
    mul_nonneg a.le (sq_nonneg r)]

theorem Bending.descent (i : Bending u P Q) (x v : Point) (g : ℝ)
    (a : 0<η) (b : η<r)
    (j : η*(g-r^2)-η*r^2≤u (x+η • v)) (k : u (x+(η/2) • v)≤η/2*g+η*r^2) :
    r*g-u (x+r • v)≤6*r^3+r*∫ y in Icc (η/2) r, (Q (x+y • v)).eval v := by
  have t : Continuous (fun y : ℝ => x+y • v) := by fun_prop
  apply secantEstimate (i.smooth.lineDer x v) ((i.smooth.dirField v).lineDer x v)
    (((i.smooth.dirField v).dirField v).diff.continuous.comp t)
    ((i.inner.ev v).cont.comp t) (fun y => i.sub _ v) _ a b j k
  intro y
  dsimp only [Function.comp_apply]
  rw [←i.smooth.evalHess,←i.split,Form.minusEval]
  linarith only [i.pos (x+y • v) v]

#print axioms secantEstimate
#print axioms Bending.descent
end Rhombus
