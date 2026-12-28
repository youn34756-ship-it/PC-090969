import Polarization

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

theorem SmoothField.plus (k : SmoothField u) (i : SmoothField f) : SmoothField (u+f) :=
  ⟨k.diff.add i.diff,k.compact.add i.compact⟩
theorem SmoothField.minus (k : SmoothField u) (i : SmoothField f) : SmoothField (u-f) :=
  ⟨k.diff.sub i.diff,k.compact.sub i.compact⟩
theorem SmoothField.times (k : SmoothField u) (i : SmoothField f) : SmoothField (u*f) :=
  ⟨k.diff.mul i.diff,i.compact.mul_left⟩

theorem SmoothField.dirAdd (k : SmoothField u) (i : SmoothField f) (v : Point) :
    dir (u+f) v=dir u v+dir f v := by
  ext x;unfold dir
  rw [((k.gradient x).hasFDerivAt.add (i.gradient x).hasFDerivAt).fderiv];rfl

theorem SmoothField.dirSub (k : SmoothField u) (i : SmoothField f) (v : Point) :
    dir (u-f) v=dir u v-dir f v := by
  ext x;unfold dir
  rw [((k.gradient x).hasFDerivAt.sub (i.gradient x).hasFDerivAt).fderiv];rfl

theorem SmoothField.dirMul (k : SmoothField u) (i : SmoothField f) (v : Point) :
    dir (u*f) v=u*dir f v+f*dir u v := by
  ext x;unfold dir
  rw [((k.gradient x).hasFDerivAt.mul (i.gradient x).hasFDerivAt).fderiv];simp

def splice (m : Mask) (w : Point) (u : Point → ℝ) := u+m.weight*(sweep w u-u)

theorem SmoothField.spliceField (k : SmoothField u) (m : Mask) (w : Point) :
    SmoothField (splice m w u) := k.plus (m.good.times ((k.sweepField w).minus k))

theorem spliceSupport (m : Mask) (w : Point) (u : Point → ℝ) {a : ℝ}
    (q : 1≤a) (i : fitsScale u a) : fitsScale (splice m w u) a := by
  intro x j
  by_cases n : x∈tsupport m.root
  · have h : |x.1|+2*|x.2|<2 := m.inside n
    linarith
  apply i
  by_contra b
  have p := (notMem_tsupport_iff_eventuallyEq.mp n).and
    (notMem_tsupport_iff_eventuallyEq.mp b)
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) j
  filter_upwards [p] with y r
  simp [splice,Mask.weight,r.1,r.2]

theorem SmoothField.spliceDir (k : SmoothField u) (m : Mask) (w v x : Point) :
    (hess (splice m w u) x).eval v=
      (1-m.weight x)*(hess u x).eval v+
      m.weight x*sweep w (fun y => (hess u y).eval v) x+
      2*dir m.weight v x*(dir (sweep w u) v x-dir u v x)+
      (hess m.weight x).eval v*(sweep w u x-u x) := by
  rw [(k.spliceField m w).evalHess]
  have s := k.sweepField w
  have d := s.minus k
  unfold splice
  rw [k.dirAdd (m.good.times d),m.good.dirMul d,(k.dirField v).dirAdd
    ((m.good.times (d.dirField v)).plus (d.times (m.good.dirField v))),
    (m.good.times (d.dirField v)).dirAdd (d.times (m.good.dirField v)),
    m.good.dirMul (d.dirField v),d.dirMul (m.good.dirField v),s.dirSub k,
    (s.dirField v).dirSub (k.dirField v),k.sweepDir,(k.dirField v).sweepDir]
  simp only [k.evalHess,m.good.evalHess,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  ring

#print axioms SmoothField.plus
#print axioms SmoothField.minus
#print axioms SmoothField.times
#print axioms SmoothField.dirAdd
#print axioms SmoothField.dirSub
#print axioms SmoothField.dirMul
#print axioms SmoothField.spliceField
#print axioms spliceSupport
#print axioms SmoothField.spliceDir
end Rhombus
