import SmoothImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open scoped ContDiff
variable {u : Point → ℝ} {x y z : Point} {a b d t : ℝ}


def omega : Set Point := {p | |p.1|+2*|p.2|<2}
theorem openPlate : IsOpen omega := isOpen_lt (by fun_prop) continuous_const

def ex : Point := (1,0)
def ey : Point := (0,1)
def dir (u : Point → ℝ) (v z : Point) := fderiv ℝ u z v

/-- Entries of a symmetric 2 by 2 matrix, in the order xx, xy, yy. -/
structure Form where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def hess (u : Point → ℝ) (z : Point) : Form :=
  ⟨dir (dir u ex) ex z,dir (dir u ex) ey z,dir (dir u ey) ey z⟩

def Form.tr (A : Form) := A.xx+A.yy
def Form.rad (A : Form) := Real.sqrt ((A.xx-A.yy)^2+4*A.xy^2)
def Form.hi (A : Form) := (A.tr+A.rad)/2
def Form.lo (A : Form) := (A.tr-A.rad)/2
def Form.nuclear (A : Form) := |A.hi|+|A.lo|

theorem Form.roots (A : Form) (t : ℝ) :
    (A.xx-t)*(A.yy-t)-A.xy^2=(t-A.hi)*(t-A.lo) := by
  have h : A.rad^2=(A.xx-A.yy)^2+4*A.xy^2 := Real.sq_sqrt (by positivity)
  unfold hi lo tr
  linear_combination h/4

theorem Form.maxNorm (A : Form) : A.nuclear=max |A.tr| A.rad := by
  rw [nuclear,hi,lo,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),add_comm,
    ←add_div,absSum,abs_of_nonneg (show 0≤A.rad from Real.sqrt_nonneg _)]
  ring

def energy (u : Point → ℝ) := ∫ z, (hess u z).nuclear

structure SmoothField (u : Point → ℝ) : Prop where
  diff : ContDiff ℝ ∞ u
  compact : HasCompactSupport u

structure TestVelocity (u : Point → ℝ) : Prop extends SmoothField u where
  support : tsupport u⊆omega
  volume : 0<mass u

def smoothRatios := {r : ℝ | ∃ u, TestVelocity u ∧ r=5*energy u/mass u}
def pressure := sInf smoothRatios

theorem SmoothField.dirField (k : SmoothField u) (v : Point) : SmoothField (dir u v) := by
  refine ⟨(k.diff.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const,?_⟩
  exact (k.compact.fderiv ℝ).comp_left (g:=fun f : Point →L[ℝ] ℝ => f v) rfl

theorem SmoothField.int (k : SmoothField u) : Integrable u :=
  k.diff.continuous.integrable_of_hasCompactSupport k.compact

theorem SmoothField.gradient (k : SmoothField u) : Differentiable ℝ u :=
  k.diff.differentiable (by simp)

#print axioms openPlate
#print axioms Form.roots
#print axioms Form.maxNorm
#print axioms SmoothField.dirField
#print axioms SmoothField.int
#print axioms SmoothField.gradient
end Rhombus
