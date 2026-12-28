import CompactField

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


def totalT (P Q : Point → Form) (x : Point) := traceF P x+traceF Q x
def remainder (P Q : Point → Form) (x : Point) := (P x).slack (Q x)

theorem Bending.total (i : Bending u P Q) : Supported (totalT P Q) :=
  i.reg.tr.add i.inner.tr

theorem Bending.totalPos (i : Bending u P Q) (x : Point) : 0≤totalT P Q x :=
  add_nonneg (i.pos x).tr (i.sub x).tr

theorem Bending.balance (i : Bending u P Q) : mass (traceF P)=mass (traceF Q) := by
  apply sub_eq_zero.mp
  unfold mass
  rw [←integral_sub i.reg.tr.int i.inner.tr.int]
  convert i.smooth.traceZero using 2
  ext x
  rw [←i.split]
  simp only [Form.tr,Form.minus,traceF]
  ring

theorem Bending.totalMass (i : Bending u P Q) : mass (totalT P Q)=2*mass (traceF P) := by
  unfold totalT
  unfold mass
  rw [integral_add i.reg.tr.int i.inner.tr.int]
  change mass (traceF P)+mass (traceF Q)=2*mass (traceF P)
  linarith [i.balance]

theorem Bending.leftover (i : Bending u P Q) :
    Integrable (remainder P Q) ∧ (∀ x, 0≤remainder P Q x) ∧
    mass (remainder P Q)=mass (totalT P Q)-energy u := by
  have e : remainder P Q=fun x => totalT P Q x-(hess u x).nuclear := by
    funext x; rw [←i.split]; rfl
  refine ⟨by rw [e];exact i.total.int.sub i.smooth.energyInt,
    fun x => (i.pos x).slack (i.sub x),?_⟩
  rw [e,mass,integral_sub i.total.int i.smooth.energyInt]
  rfl

theorem Bending.budget (i : Bending u P Q) (a : 0<h) (f : fitsScale u h) :
    h^2*(5*mass (remainder P Q))≤h^2*(5*mass (totalT P Q))-pressure*mass u := by
  rw [i.leftover.2.2]
  linarith only [i.smooth.lowerBound a f]

theorem RimConvergence.initialCost (l : RimConvergence R φ c)
    (k : SmoothField ψ) (p : ∀ x, 0≤ψ x) :
    mass (totalT (Form.boundaryPart c ψ) (Form.innerPart c ψ))=2*mass ψ := by
  rw [(l.bending k p).totalMass]
  have e : traceF (Form.boundaryPart c ψ)=rimSpread c ψ :=
    funext fun x => l.boundaryTraceSum (k.reflectField x).diff.continuous
  rw [e,(show mass (rimSpread c ψ)=mass ψ from (l.rimSpreadInt k).2)]

#print axioms Bending.total
#print axioms Bending.totalPos
#print axioms Bending.balance
#print axioms Bending.totalMass
#print axioms Bending.leftover
#print axioms Bending.budget
#print axioms RimConvergence.initialCost
end Rhombus
