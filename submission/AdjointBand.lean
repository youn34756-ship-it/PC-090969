import ShiftBounds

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

def adjValue (m : Mask) (P : Point → Form) (f : Point → ℝ) (w x v : Point) :=
  (P x).eval v*along (-w) m.weight x+
  2*((P x).cross v w*moment (-w) 1 (dir m.weight v) x)+
  ((P x).eval w*moment (-w) 2 (fun y => (hess m.weight y).eval v) x)/2+
  2*sizeSq v*sizeSq w*(f x*along (-w) m.fee x)

theorem Regular.adjCC (i : Regular P) (j : Supported f) (m : Mask) (w v : Point) :
    Supported (fun x => adjValue m P f w x v) := by
  have a := m.good.cc.line (-w)
  have b := (m.good.dirField v).cc.mom (-w) 1
  have c := (m.good.regular.ev v).mom (-w) 2
  have d := m.feeCC.line (-w)
  exact (((a.mul (i.ev v).cont).add ((b.mul (i.bil v w).cont).mul continuous_const)).add
    ((c.mul (i.ev w).cont).half)).add ((d.mul j.cont).mul continuous_const)

theorem swapLine (i : Supported u) (d : Supported f) (w : Point) :
    (∫ x, f x*along w u x)=(∫ x, u x*along (-w) f x) := by
  simpa only [momentZero] using i.transfer d w 0

theorem massPlus (i : Supported u) (d : Supported f) :
    mass (fun x => u x+f x)=mass u+mass f := integral_add i.int d.int

theorem massAvg (i : Supported u) (d : Supported f) :
    mass (fun x => (u x+f x)/2)=(mass u+mass f)/2 := by
  unfold mass
  rw [integral_div,integral_add i.int d.int]

theorem bandSwap (i : Regular P) (j : Supported f) (m : Mask) (w v : Point) :
    mass (fun x => bandValue m P f w x v)=mass (fun x => adjValue m P f w x v) := by
  have a := i.ev v
  have b := i.bil v w
  have c := i.ev w
  have r := m.good.cc
  have s := (m.good.dirField v).cc
  have t := m.good.regular.ev v
  have d := m.feeCC
  have k := ((a.line w).mul r.cont)
  have l := ((b.mom w 1).mul s.cont)
  have n := ((c.mom w 2).mul t.cont)
  have o := ((j.line w).mul d.cont)
  have e : (fun x => bandValue m P f w x v)=fun x =>
      m.weight x*along w (fun y => (P y).eval v) x+
      2*(dir m.weight v x*moment w 1 (fun y => (P y).cross v w) x)+
      ((hess m.weight x).eval v*moment w 2 (fun y => (P y).eval w) x)/2+
      2*sizeSq v*sizeSq w*(m.fee x*along w f x) := by
    funext x;unfold bandValue;ring
  rw [e]
  unfold adjValue
  rw [massPlus ((k.add (l.mul continuous_const)).add n.half) (o.mul continuous_const),
    massPlus (k.add (l.mul continuous_const)) n.half,massPlus k (l.mul continuous_const)]
  have p := ((r.line (-w)).mul a.cont)
  have q := ((s.mom (-w) 1).mul b.cont)
  have z := ((t.mom (-w) 2).mul c.cont)
  have y := ((d.line (-w)).mul j.cont)
  rw [massPlus ((p.add (q.mul continuous_const)).add z.half) (y.mul continuous_const),
    massPlus (p.add (q.mul continuous_const)) z.half,massPlus p (q.mul continuous_const)]
  simp only [mass,integral_const_mul,integral_div,swapLine a r,swapLine j d,b.transfer s,c.transfer t]

#print axioms Regular.adjCC
#print axioms swapLine
#print axioms massPlus
#print axioms massAvg
#print axioms bandSwap
end Rhombus
