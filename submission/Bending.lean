import MomentTaylor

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


def Form.rot (v : Point) : Point := (-v.2,v.1)

theorem Form.traceEval (A : Form) (v : Point) :
    A.eval v+A.eval (rot v)=A.tr*sizeSq v := by
  simp only [rot,eval,tr,sizeSq]; ring

theorem Form.positive.upper (p : A.positive) (v : Point) :
    A.eval v≤A.tr*sizeSq v := by
  rw [←A.traceEval]
  exact le_add_of_nonneg_right (p _)

theorem Form.positive.crossBound (p : A.positive) (v w : Point) :
    |A.cross v w|≤A.tr*(sizeSq v+sizeSq w)/2 := by
  have a := p (v+w)
  have b := p (v-w)
  have i := p.upper v
  have j := p.upper w
  simp only [eval,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at a b i j
  unfold Form.cross
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Form.positive.complete (p : A.positive) (a b : ℝ) (v w : Point) :
    0≤a^2*A.eval v+2*a*b*A.cross v w+b^2*A.eval w := by
  have r := p (a • v+b • w)
  simp only [eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at r
  unfold eval Form.cross
  linarith

def Regular (P : Point → Form) :=
  ∀ v, Continuous (fun x => (P x).eval v) ∧ HasCompactSupport (fun x => (P x).eval v)

structure Bending (u : Point → ℝ) (P Q : Point → Form) : Prop where
  smooth : SmoothField u
  reg : Regular P
  inner : Regular Q
  pos : ∀ x, (P x).positive
  sub : ∀ x, (Q x).positive
  split : ∀ x, (P x).minus (Q x)=hess u x

def traceF (P : Point → Form) (x : Point) := (P x).tr

theorem Regular.trace (p : Regular P) :
    Continuous (traceF P) ∧ HasCompactSupport (traceF P) := by
  rw [show traceF P=(fun x => (P x).eval ex)+(fun x => (P x).eval ey) by
    ext;simp [traceF,Form.tr,Form.eval,ex,ey]]
  exact ⟨(p ex).1.add (p ey).1,(p ex).2.add (p ey).2⟩

theorem Regular.cross (p : Regular P) (v w : Point) :
    Continuous (fun x => (P x).cross v w) ∧ HasCompactSupport (fun x => (P x).cross v w) := by
  rw [show (fun x => (P x).cross v w)=fun x =>
      ((P x).eval (v+w)-(P x).eval (v-w))/4 by
    ext; simp only [Form.cross,Form.eval,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub];ring]
  exact ⟨((p _).1.sub (p _).1).div_const _,((p _).2.sub (p _).2).comp_left
    (g:=fun a : ℝ => a/4) (by simp)⟩

theorem SmoothField.regular (k : SmoothField u) : Regular (hess u) := by
  intro v
  simp only [k.evalHess]
  exact ⟨((k.dirField v).dirField v).diff.continuous,((k.dirField v).dirField v).compact⟩

#print axioms Form.traceEval
#print axioms Form.positive.upper
#print axioms Form.positive.crossBound
#print axioms Form.positive.complete
#print axioms Regular.trace
#print axioms Regular.cross
#print axioms SmoothField.regular
end Rhombus
