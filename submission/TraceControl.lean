import TinySmooth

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

theorem alongBound (i : Continuous u) (p : ∀ y, |u y|≤C) (w x : Point) :
    |along w u x|≤C := by simpa only [momentZero] using momentBound i p 0 w x

theorem sweepBound (i : Continuous u) (p : ∀ y, |u y|≤C) (w x : Point) :
    |sweep w u x|≤C := by
  rw [sweep,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (along w u x) (along (-w) u x),alongBound i p w x,alongBound i p (-w) x]

theorem SmoothField.sweepBound (i : SmoothField u) (p : LipschitzWith K u)
    (e : sizeSq v=1) (a : 0<h) (x : Point) :
    |sweep (h • v) (fun y => (hess u y).eval v) x|≤K/h := by
  have t : ‖v‖≤1 := by nlinarith [maxSize v]
  have d (y : Point) : |dir u v y|≤K :=
    (dirBound _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) t).trans
      (norm_fderiv_le_of_lipschitz ℝ p))
  have b := ((i.dirField v).dirField v).diff.continuous
  have n := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=-h) (b:=h) (fun r _ => (i.dirField v).lineDer x v r)
    ((b.comp (show Continuous (fun t : ℝ => x+t • v) by fun_prop)).intervalIntegrable _ _)
  simp only [i.evalHess]
  rw [le_div_iff₀ a]
  have q := (sweepAxis a b x v).trans n
  have j := abs_sub _ _ |>.trans (add_le_add (d (x+h • v)) (d (x+(-h) • v)))
  rw [←q,abs_mul,abs_of_pos (show 0<2*h by positivity)] at j
  linarith

theorem SmoothField.trLocal (i : SmoothField u) (p : LipschitzWith K u)
    (a : 0<h) (x : Point) :
    |squareAvg h (traceF (hess u)) x|≤2*K/h := by
  let f := fun y => (hess u y).eval ex
  let g := fun y => (hess u y).eval ey
  have k := (i.regular.ev ex).cont
  have j := (i.regular.ev ey).cont
  have b := Rhombus.sweepBound (sweepContinuous k (row h))
    (i.sweepBound p sizeX a) (col h) x
  have c := Rhombus.sweepBound (sweepContinuous j (col h))
    (i.sweepBound p sizeY a) (row h) x
  rw [←swapSweep a j] at c
  have d : squareAvg h (traceF (hess u)) x=squareAvg h f x+squareAvg h g x := by
    apply mul_left_cancel₀ (by positivity : 4*h^2≠0)
    rw [mul_add,squareIntegral a i.regular.tr.cont,squareIntegral a k,squareIntegral a j,
      ←integral_add (k.continuousOn.integrableOn_compact (sqBoxCompact x h))
       (j.continuousOn.integrableOn_compact (sqBoxCompact x h))]
    simp [traceF,Form.tr,Form.eval,ex,ey]
  rw [d]
  exact (abs_add_le _ _).trans ((add_le_add b c).trans_eq (by ring))

#print axioms alongBound
#print axioms sweepBound
#print axioms SmoothField.sweepBound
#print axioms SmoothField.trLocal
end Rhombus
