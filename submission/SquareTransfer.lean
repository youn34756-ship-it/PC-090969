import TraceControl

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

theorem squareCont (i : Continuous u) (h : ℝ) : Continuous (squareAvg h u) :=
  sweepContinuous (sweepContinuous i _) _

theorem sweepPlus (i : Continuous u) (j : Continuous f) (v x : Point) :
    sweep v (fun y => u y+f y) x=sweep v u x+sweep v f x := by
  simp only [sweep,along,integral_add (alongInt i x _) (alongInt j x _)]
  ring

theorem squareSub (i : Supported u) (j : Supported f) (h : ℝ) (x : Point) :
    squareAvg h (fun y => u y-f y) x=squareAvg h u x-squareAvg h f x := by
  have k {a b : Point → ℝ} (p : Supported a) (q : Supported b) (v y : Point) :
      sweep v (fun z => a z-b z) y=sweep v a y-sweep v b y := by
    simp only [sweep,alongSub p q]; ring
  rw [squareAvg,funext (k i j (row h)),k (i.mean _) (j.mean _)]
  rfl

theorem patchTrace (i : Regular P) (j : Regular Q) (a : 0≤h) (e : coreMask m h x) :
    (patchP m h P Q x).tr=squareAvg h (traceF P) x ∧
    (patchQ m h P Q x).tr=squareAvg h (traceF Q) x := by
  have u (A : Form) : A.tr=A.eval ex+A.eval ey := by simp [Form.tr,Form.eval,ex,ey]
  have t {D : Point → Form} (k : Regular D) :
      squareAvg h (traceF D) x=squareAvg h (fun y => (D y).eval ex) x+
        squareAvg h (fun y => (D y).eval ey) x := by
    have b := (k.ev ex).cont
    have d := (k.ev ey).cont
    simp only [squareAvg,show traceF D=fun y => (D y).eval ex+(D y).eval ey from funext fun y => u _,funext (sweepPlus b d (row h)),sweepPlus (sweepContinuous b _) (sweepContinuous d _)]
  exact ⟨by rw [u,t i,(patchEval i j a e ex).1,(patchEval i j a e ey).1],
    by rw [u,t j,(patchEval i j a e ex).2,(patchEval i j a e ey).2]⟩

theorem Bending.traceDiff (i : Bending u P Q) (p : LipschitzWith K u)
    (a : 0<h) (e : coreMask m h x) :
    (patchQ m h P Q x).tr ≤ (patchP m h P Q x).tr+2*K/h := by
  have r : traceF (hess u)=fun y => traceF P y-traceF Q y := by
    funext y;unfold traceF;rw [←i.split];simp only [Form.tr,Form.minus];ring
  have z := i.smooth.trLocal p a x
  rw [r,squareSub i.reg.tr i.inner.tr] at z
  rw [(patchTrace i.reg i.inner a.le e).1,(patchTrace i.reg i.inner a.le e).2]
  linarith only [(abs_le.mp z).1]

#print axioms squareCont
#print axioms sweepPlus
#print axioms squareSub
#print axioms patchTrace
#print axioms Bending.traceDiff
end Rhombus
