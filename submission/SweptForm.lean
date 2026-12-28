import MaskEstimates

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

def bandValue (m : Mask) (P : Point → Form) (f : Point → ℝ) (w x v : Point) :=
  m.weight x*along w (fun y => (P y).eval v) x+
  2*dir m.weight v x*moment w 1 (fun y => (P y).cross v w) x+
  ((hess m.weight x).eval v/2)*moment w 2 (fun y => (P y).eval w) x+
  (2*m.fee x*sizeSq v*sizeSq w)*along w f x

def updateValue (m : Mask) (P : Point → Form) (f : Point → ℝ) (w x v : Point) :=
  (1-m.weight x)*(P x).eval v+(bandValue m P f w x v+bandValue m P f (-w) x v)/2

def assemble (g : Point → ℝ) : Form := ⟨g ex,(g (1,1)-g ex-g ey)/2,g ey⟩
def upgrade (m : Mask) (P : Point → Form) (f : Point → ℝ) (w x : Point) :=
  assemble (updateValue m P f w x)

theorem Regular.bandCC (i : Regular P) (d : Supported f) (m : Mask) (w v : Point) :
    Supported (fun x => bandValue m P f w x v) := by
  have a := m.good.diff.continuous
  have b := (m.good.dirField v).diff.continuous
  have c := (m.good.regular.ev v).cont
  have e := m.feeCont
  unfold bandValue
  exact (((((i.ev v).line w).mul a).add
    (((i.bil v w).mom w 1).mul (continuous_const.mul b))).add
    (((i.ev w).mom w 2).mul (c.div_const _))).add
    ((d.line w).mul (by fun_prop))

theorem bandIntegral (i : Regular P) (d : Supported f) (m : Mask) (w x v : Point) :
    bandValue m P f w x v=∫ t in Twice,
      m.weight x*(P (x+t • w)).eval v+
      2*(1-t)*dir m.weight v x*(P (x+t • w)).cross v w+
      (1-t)^2*((hess m.weight x).eval v/2)*(P (x+t • w)).eval w+
      (2*m.fee x*sizeSq v*sizeSq w)*f (x+t • w) := by
  have a := (alongInt (i.ev v).cont x w).const_mul (m.weight x)
  have b := (momentInt (i.bil v w).cont w x 1).const_mul (2*dir m.weight v x)
  have c := (momentInt (i.ev w).cont w x 2).const_mul ((hess m.weight x).eval v/2)
  have e := (alongInt d.cont x w).const_mul (2*m.fee x*sizeSq v*sizeSq w)
  unfold bandValue along moment
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add a b]
  rw [←integral_add (f:=fun t => m.weight x*(P (x+t • w)).eval v+
    2*dir m.weight v x*((1-t)^1*(P (x+t • w)).cross v w)) (a.add b) c]
  rw [←integral_add (f:=fun t => m.weight x*(P (x+t • w)).eval v+
    2*dir m.weight v x*((1-t)^1*(P (x+t • w)).cross v w)+
    ((hess m.weight x).eval v/2)*((1-t)^2*(P (x+t • w)).eval w)) ((a.add b).add c) e]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  ring

theorem bandPositive (i : Regular P) (d : Supported f) (m : Mask) (w x v : Point)
    (p : ∀ y, (P y).positive) (r : ∀ y, traceF P y≤f y) :
    0≤bandValue m P f w x v := by
  rw [bandIntegral i d]
  exact setIntegral_nonneg measurableSet_Icc fun t j => m.penalty x v w (p _) j (r _)

#print axioms Regular.bandCC
#print axioms bandIntegral
#print axioms bandPositive
end Rhombus
