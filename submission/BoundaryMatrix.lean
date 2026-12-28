import Cancellation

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

def boundaryMatrix (c : Curve) (ψ : Point → ℝ) : Form :=
  ⟨boundaryPair c ex ψ,(boundaryPair c (1,1) ψ-boundaryPair c ex ψ-boundaryPair c ey ψ)/2,
    boundaryPair c ey ψ⟩

theorem RimConvergence.boundaryTraceSum (l : RimConvergence R φ c) (i : Continuous ψ) :
    (boundaryMatrix c ψ).tr=boundaryWeight c ψ := by
  simpa [Form.tr,boundaryMatrix,ex,ey] using l.boundarySum i ex

theorem RimConvergence.boundaryEval (l : RimConvergence R φ c) (i : Continuous ψ) (v : Point) :
    (boundaryMatrix c ψ).eval v=boundaryPair c v ψ := by
  let a := v.1^2-v.1*v.2
  let b := v.1*v.2
  let d := v.2^2-v.1*v.2
  have e : (boundaryMatrix c ψ).eval v=
      (boundaryPair c ex ψ*a+boundaryPair c (1,1) ψ*b)+boundaryPair c ey ψ*d := by
    simp only [Form.eval,boundaryMatrix,a,b,d]
    ring
  have k := l.densityInt (F:=ψ ∘ c.z)
  have m := (k ex (i.comp l.cont)).mul_const a
  have n := (k (1,1) (i.comp l.cont)).mul_const b
  have o := (k ey (i.comp l.cont)).mul_const d
  rw [e]
  unfold boundaryPair
  rw [←integral_mul_const,←integral_mul_const,←integral_mul_const,←integral_add m n,
    ←integral_add (show IntegrableOn (fun t => density c ex (ψ ∘ c.z) t*a+density c (1,1) (ψ ∘ c.z) t*b) (Ico (0:ℝ) (1/2)) volume
      from m.add n) o]
  apply setIntegral_congr_fun measurableSet_Ico
  intro s _
  simp only [density,dotN,proj,ex,ey,a,b,d]
  ring

def Form.boundaryPart (c : Curve) (ψ : Point → ℝ) (x : Point) :=
  boundaryMatrix c (reflected ψ x)

def Form.innerPart (c : Curve) (ψ : Point → ℝ) (x : Point) :=
  (boundaryPart c ψ x).minus (hess (blur (envelope c c.g) ψ) x)

theorem Form.minusEval (A B : Form) (v : Point) :
    (A.minus B).eval v=A.eval v-B.eval v := by
  simp only [eval,minus]
  ring

theorem RimConvergence.splitHess (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (x : Point) :
    (Form.boundaryPart c ψ x).positive ∧ (Form.innerPart c ψ x).positive ∧
    (Form.boundaryPart c ψ x).minus (Form.innerPart c ψ x)=hess (blur (envelope c c.g) ψ) x := by
  have i := k.reflectField x
  simp only [Form.innerPart,Form.boundaryPart]
  refine ⟨fun v => ?_,fun v => ?_,?_⟩
  · rw [l.boundaryEval i.diff.continuous]
    exact l.boundaryNonneg (fun _ => p _) v
  · rw [Form.minusEval,l.cap.blurHess k,l.boundaryEval i.diff.continuous]
    exact sub_nonneg.mpr (l.weakBound i (fun _ => p _) v)
  simp [Form.minus]

#print axioms RimConvergence.boundaryTraceSum
#print axioms RimConvergence.boundaryEval
#print axioms Form.minusEval
#print axioms RimConvergence.splitHess
end Rhombus
