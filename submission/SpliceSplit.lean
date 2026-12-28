import Splice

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

theorem Regular.up (i : Regular P) (d : Supported f) (m : Mask) (w : Point) :
    Regular (upgrade m P f w) := by
  intro v
  simp only [upgradeEval i,updateValue]
  have a := ((i.ev v).mul (u:=fun x => 1-m.weight x) (continuous_const.sub m.good.diff.continuous)).add
    (((i.bandCC d m w v).add (i.bandCC d m (-w) v)).half)
  exact ⟨a.cont,a.compact⟩

theorem upgradePos (i : Regular P) (d : Supported f) (m : Mask) (w x : Point)
    (p : ∀ y, (P y).positive) (r : ∀ y, traceF P y≤f y) :
    (upgrade m P f w x).positive := by
  intro v
  rw [upgradeEval i,updateValue]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (m.bounds x).2) (p _ _))
    (div_nonneg (add_nonneg (bandPositive i d m w x v p r)
      (bandPositive i d m (-w) x v p r)) (by norm_num))

theorem momentSub (i : Supported f) (d : Supported u) (w x : Point) (j : ℕ) :
    moment w j (fun y => f y-u y) x=moment w j f x-moment w j u x := by
  simp only [moment,mul_sub, integral_sub (momentInt i.cont w x j) (momentInt d.cont w x j)]

theorem alongSub (i : Supported f) (d : Supported u) (w x : Point) :
    along w (fun y => f y-u y) x=along w f x-along w u x := by
  simpa only [momentZero] using momentSub i d w x 0

theorem Form.crossSub (A B : Form) (v w : Point) :
    (A.minus B).cross v w=A.cross v w-B.cross v w := by
  simp only [cross,minus];ring

theorem Bending.updated (i : Bending u P Q) (m : Mask) (w x v : Point) :
    ((upgrade m P (totalT P Q) w x).minus (upgrade m Q (totalT P Q) w x)).eval v=
    (hess (splice m w u) x).eval v := by
  rw [Form.minusEval,upgradeEval i.reg,upgradeEval i.inner,i.smooth.spliceDir,
    i.smooth.sweepFirst,i.smooth.sweepTaylor]
  simp only [sweep,←i.split,Form.minusEval,Form.crossSub,alongSub (i.reg.ev _) (i.inner.ev _),
    momentSub (i.reg.ev _) (i.inner.ev _),momentSub (i.reg.bil _ _) (i.inner.bil _ _),
    updateValue,bandValue]
  ring

theorem Form.eq_eval (e : ∀ v, A.eval v=B.eval v) : A=B := by
  have a := e ex
  have b := e ey
  have c := e (1,1)
  simp [Form.eval,ex,ey] at a b c
  have d : A.xy=B.xy := by linarith
  cases A;cases B
  simp_all

theorem Bending.update (i : Bending u P Q) (m : Mask) (w : Point) :
    Bending (splice m w u) (upgrade m P (totalT P Q) w) (upgrade m Q (totalT P Q) w) :=
  ⟨i.smooth.spliceField m w,i.reg.up i.total m w,i.inner.up i.total m w,
    fun x => upgradePos i.reg i.total m w x i.pos (fun y => le_add_of_nonneg_right (i.sub y).tr),
    fun x => upgradePos i.inner i.total m w x i.sub (fun y => le_add_of_nonneg_left (i.pos y).tr),
    fun x => Form.eq_eval (i.updated m w x)⟩

#print axioms Regular.up
#print axioms upgradePos
#print axioms momentSub
#print axioms alongSub
#print axioms Form.crossSub
#print axioms Bending.updated
#print axioms Form.eq_eval
#print axioms Bending.update
end Rhombus
