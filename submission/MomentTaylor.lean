import PathMoment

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

def Form.cross (A : Form) (v w : Point) :=
  A.xx*v.1*w.1+A.xy*(v.1*w.2+v.2*w.1)+A.yy*v.2*w.2

def sizeSq (v : Point) := v.1^2+v.2^2

theorem sizePos (v : Point) : 0≤sizeSq v := by unfold sizeSq; positivity

theorem Form.diagonal (A : Form) (v : Point) : A.cross v v=A.eval v := by
  unfold cross eval;ring

theorem SmoothField.crossHess (k : SmoothField u) (v w x : Point) :
    (hess u x).cross v w=dir (dir u v) w x := by
  have h := k.mixed ex ey x
  simp only [Form.cross,hess,k.second] at h ⊢
  have e (a : Point) : a=a.1 • ex+a.2 • ey := by ext <;> simp [ex,ey]
  conv_rhs => rw [e v,e w]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [h];ring

theorem dirNeg (u : Point → ℝ) (w : Point) : dir u (-w) = -dir u w := by
  funext x; simp [dir]

theorem SmoothField.meanShift (k : SmoothField u) (w x : Point) :
    along w u x=u x+moment w 1 (dir u w) x := by
  have h := momentStep k w x 0
  rw [momentZero] at h
  norm_num at h
  linarith

theorem SmoothField.meanTaylor (k : SmoothField u) (w x : Point) :
    along w u x=u x+dir u w x/2+
      moment w 2 (fun y => (hess u y).eval w) x/2 := by
  have e := momentStep (k.dirField w) w x 1
  norm_num at e
  simp only [k.evalHess]
  rw [k.meanShift];linarith

theorem SmoothField.sweepTaylor (k : SmoothField u) (w x : Point) :
    sweep w u x-u x=(moment w 2 (fun y => (hess u y).eval w) x+
      moment (-w) 2 (fun y => (hess u y).eval (-w)) x)/4 := by
  rw [sweep,k.meanTaylor,k.meanTaylor,dirNeg,Pi.neg_apply]
  ring

theorem SmoothField.sweepFirst (k : SmoothField u) (w v x : Point) :
    dir (sweep w u) v x-dir u v x=(moment w 1 (fun y => (hess u y).cross v w) x+
      moment (-w) 1 (fun y => (hess u y).cross v (-w)) x)/2 := by
  rw [k.sweepDir,sweep,(k.dirField v).meanShift,(k.dirField v).meanShift]
  simp only [k.crossHess]
  ring

#print axioms sizePos
#print axioms Form.diagonal
#print axioms SmoothField.crossHess
#print axioms dirNeg
#print axioms SmoothField.meanShift
#print axioms SmoothField.meanTaylor
#print axioms SmoothField.sweepTaylor
#print axioms SmoothField.sweepFirst
end Rhombus
