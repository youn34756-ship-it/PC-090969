import BoundaryMatrix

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

def saved (c : Curve) (ψ : Point → ℝ) (x : Point) :=
  (Form.boundaryPart c ψ x).slack (Form.innerPart c ψ x)

theorem RimConvergence.saving (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) :
    Integrable (saved c ψ) ∧ (∀ x, 0≤saved c ψ x) ∧
    (∫ x, saved c ψ x)=2*mass ψ-energy (blur (envelope c c.g) ψ) := by
  let u := blur (envelope c c.g) ψ
  have i := l.cap.blurField k
  have d : ∀ x, 0≤saved c ψ x := fun x =>
    (l.splitHess k p x).1.slack (l.splitHess k p x).2.1
  have e : saved c ψ=fun x =>
      (2*rimSpread c ψ x-(hess u x).tr)-(hess u x).nuclear := by
    funext x
    have t : (Form.boundaryPart c ψ x).tr=rimSpread c ψ x :=
      l.boundaryTraceSum (k.reflectField x).diff.continuous
    rw [saved,Form.slack,(l.splitHess k p x).2.2,←t]
    simp only [Form.tr,Form.innerPart,Form.minus,u]
    ring
  obtain ⟨m,b⟩ := l.rimSpreadInt k
  have n : Integrable (fun x => (hess u x).tr) :=
    ((i.dirField ex).dirField ex).int.add ((i.dirField ey).dirField ey).int
  have a : Integrable (fun x => 2*rimSpread c ψ x-(hess u x).tr) :=
    (m.const_mul 2).sub n
  refine ⟨e.symm ▸ (show Integrable (fun x =>
    (2*rimSpread c ψ x-(hess u x).tr)-(hess u x).nuclear) from a.sub i.energyInt),d,?_⟩
  rw [e,integral_sub a i.energyInt,integral_sub (m.const_mul 2) n,integral_const_mul,b,
    show (∫ x, (hess u x).tr)=0 from i.traceZero,sub_zero]
  rfl

theorem RimConvergence.globalSlack (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (a : 0<h) (f : fitsScale ψ h)
    (eq : pressure*optimum=10) :
    (1+2*h)^2*(∫ x, saved c ψ x) ≤ (8*h+8*h^2)*mass ψ := by
  rw [(l.saving k p).2.2]
  have b := (l.cap.blurField k).lowerBound (by positivity) (l.cap.blurSupport a f)
  rw [l.cap.blurMass k,l.envelopeExact.1,←mul_assoc,eq] at b
  linear_combination b/5

theorem strictOfExcess (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (a : 0<h) (f : fitsScale ψ h)
    (excess : (8*h+8*h^2)*mass ψ < (1+2*h)^2*(∫ x, saved c ψ x)) :
    pressure<capValue := by
  apply lt_of_lt_of_le _ Example.capValueLower
  apply (lt_div_iff₀ optimum_pos).mpr
  exact pressureUpper.lt_of_ne fun eq => excess.not_ge (l.globalSlack k p a f eq)

#print axioms RimConvergence.saving
#print axioms RimConvergence.globalSlack
#print axioms strictOfExcess
end Rhombus
