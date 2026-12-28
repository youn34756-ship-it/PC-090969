import LocalVolume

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

def nextP (m : Mask) (w : Point) (P Q : Point → Form) := upgrade m P (totalT P Q) w
def nextQ (m : Mask) (w : Point) (P Q : Point → Form) := upgrade m Q (totalT P Q) w
def row (h : ℝ) := h • ex
def col (h : ℝ) := h • ey
def patch (m : Mask) (h : ℝ) (u : Point → ℝ) :=
  splice m (col h) (splice m (row h) u)
def patchP (m : Mask) (h : ℝ) (P Q : Point → Form) :=
  nextP m (col h) (nextP m (row h) P Q) (nextQ m (row h) P Q)
def patchQ (m : Mask) (h : ℝ) (P Q : Point → Form) :=
  nextQ m (col h) (nextP m (row h) P Q) (nextQ m (row h) P Q)

theorem sizeX : sizeSq ex=1 := by simp [sizeSq,ex]
theorem sizeY : sizeSq ey=1 := by simp [sizeSq,ey]

theorem Bending.patchField (i : Bending u P Q) (m : Mask) (h : ℝ) :
    Bending (patch m h u) (patchP m h P Q) (patchQ m h P Q) :=
  (i.update _ _).update _ _

theorem Bending.patchUpper (i : Bending u P Q) (d : ∀ y, m.fee y≤C) (h : ℝ) :
    mass (totalT (patchP m h P Q) (patchQ m h P Q))≤(1+24*C*h^2)^2*mass (totalT P Q) := by
  have c := (m.feePos 0).trans (d 0)
  apply ((i.update m (row h)).updateMass d sizeY h).trans
  rw [sq (1+_),mul_assoc (1+_)]
  exact mul_le_mul_of_nonneg_left (i.updateMass d sizeX h) (by positivity)

theorem Bending.patchLower (i : Bending u P Q) (p : ∀ x, 0≤u x) (d : ∀ y, m.fee y≤C)
    (a : C*h^2≤1) : (1-C*h^2)^2*mass u ≤ mass (patch m h u) := by
  apply le_trans _ (spliceLower (i.smooth.spliceField m (row h))
    (splicePos _ _ p) d sizeY h)
  rw [sq (1-_),mul_assoc (1-_)]
  exact mul_le_mul_of_nonneg_left (spliceLower i.smooth p d sizeX h) (sub_nonneg.mpr a)

theorem patchSupport (m : Mask) (h : ℝ) {a : ℝ}
    (q : 1≤a) (i : fitsScale u a) : fitsScale (patch m h u) a :=
  spliceSupport m _ _ q (spliceSupport m _ _ q i)

def squareAvg (h : ℝ) (u : Point → ℝ) := sweep (col h) (sweep (row h) u)
def squareF (P : Point → Form) (h : ℝ) (x : Point) :=
  assemble (fun v => squareAvg h (fun y => (P y).eval v) x)

#print axioms sizeX
#print axioms sizeY
#print axioms Bending.patchField
#print axioms Bending.patchUpper
#print axioms Bending.patchLower
#print axioms patchSupport
end Rhombus
