import SweptForm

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

def three (g : Point → ℝ) (v : Point) :=
  (v.1^2-v.1*v.2)*g ex+(v.1*v.2)*g (1,1)+(v.2^2-v.1*v.2)*g ey

theorem assembleEval (g : Point → ℝ) (v : Point) : (assemble g).eval v=three g v := by
  simp only [assemble,Form.eval,three];ring

theorem Form.threeEval (A : Form) (v : Point) : three A.eval v=A.eval v := by
  simp only [three,Form.eval,ex,ey];ring

theorem alongThree (i : Regular P) (w x v : Point) :
    three (fun a => along w (fun y => (P y).eval a) x) v=along w (fun y => (P y).eval v) x := by
  have k (a) := alongInt (i.ev a).cont x w
  simp only [three,along,←integral_const_mul]
  rw [←integral_add ((k ex).const_mul _) ((k (1,1)).const_mul _),
    ←integral_add (f:=fun t => (v.1^2-v.1*v.2)*(P (x+t • w)).eval ex+
      v.1*v.2*(P (x+t • w)).eval (1,1))
      (((k ex).const_mul _).add ((k (1,1)).const_mul _)) ((k ey).const_mul _)]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => (P _).threeEval v

theorem crossParts (i : Regular P) (w x v : Point) :
    moment w 1 (fun y => (P y).cross v w) x=
      v.1*moment w 1 (fun y => (P y).cross ex w) x+
      v.2*moment w 1 (fun y => (P y).cross ey w) x := by
  have k (a) := momentInt (i.bil a w).cont w x 1
  simp only [moment,←integral_const_mul]
  rw [←integral_add ((k ex).const_mul _) ((k ey).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [Form.cross,ex,ey];ring

theorem bandThree (i : Regular P) (m : Mask) (w x v : Point) (f : Point → ℝ) :
    three (bandValue m P f w x) v=bandValue m P f w x v := by
  have k := alongThree i w x v
  have h := (hess m.weight x).threeEval v
  simp only [three] at h k
  simp only [three,bandValue]
  rw [←k,←h,crossParts i w x v,crossParts i w x (1,1),dirComponents _ v,
    dirComponents _ (1,1)]
  simp only [sizeSq,ex,ey]
  ring

theorem upgradeEval (i : Regular P) (m : Mask) (f : Point → ℝ) (w x v : Point) :
    (upgrade m P f w x).eval v=updateValue m P f w x v := by
  rw [upgrade,assembleEval]
  have a := bandThree i m w x v f
  have b := bandThree i m (-w) x v f
  have e := (P x).threeEval v
  simp only [three] at a b e
  simp only [three,updateValue]
  rw [←a,←b,←e];ring

#print axioms assembleEval
#print axioms Form.threeEval
#print axioms alongThree
#print axioms crossParts
#print axioms bandThree
#print axioms upgradeEval
end Rhombus
