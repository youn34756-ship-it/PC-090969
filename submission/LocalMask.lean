import ShiftIntegral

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


theorem maxSize (v : Point) : ‖v‖^2≤sizeSq v := by
  simp only [sizeSq,Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h,sq_abs];linarith [sq_nonneg v.1]
  rw [max_eq_left h,sq_abs];linarith [sq_nonneg v.2]

theorem dirBound (u : Point → ℝ) (v x : Point) :
    |dir u v x|≤‖fderiv ℝ u x‖*‖v‖ := (fderiv ℝ u x).le_opNorm v

theorem SmoothField.hessBound (i : SmoothField u) (v x : Point) :
    |(hess u x).eval v|≤‖fderiv ℝ (fderiv ℝ u) x‖*sizeSq v := by
  rw [i.evalHess,i.second]
  apply ((fderiv ℝ (fderiv ℝ u) x v).le_opNorm v).trans
  apply (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm v) (norm_nonneg _)).trans
  rw [mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left (maxSize _) (norm_nonneg _)

structure Mask where
  root : Point → ℝ
  field : SmoothField root
  inside : tsupport root⊆omega
  range : ∀ x, root x∈Icc (0:ℝ) 1

def Mask.weight (m : Mask) (x : Point) := m.root x*m.root x
def Mask.fee (m : Mask) (x : Point) :=
  4*(dir m.root ex x ^ 2+dir m.root ey x ^ 2)+
    (|(hess m.weight x).xx|+|(hess m.weight x).xy|+|(hess m.weight x).yy|)

theorem Mask.good (m : Mask) : SmoothField m.weight :=
  ⟨m.field.diff.mul m.field.diff,m.field.compact.mul_left⟩

theorem Mask.bounds (m : Mask) (x : Point) : m.weight x∈Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := m.range x
  exact ⟨mul_nonneg a a,(mul_le_mul_of_nonneg_right b a).trans (by simpa)⟩

theorem Mask.feePos (m : Mask) (x : Point) : 0≤m.fee x := by unfold fee; positivity

theorem Mask.feeCC (m : Mask) : Supported m.fee := by
  have d (v : Point) := (m.field.dirField v).cc
  have i (v w : Point) := ((m.good.dirField v).dirField w).cc
  have e (v : Point) : Supported (fun x => dir m.root v x ^ 2) := by
    simp only [sq]
    exact (d v).mul (d v).cont
  exact (((e ex).add (e ey)).mul continuous_const).add
    (((i ex ex).abs.add (i ex ey).abs).add (i ey ey).abs)

theorem Mask.feeCont (m : Mask) : Continuous m.fee := m.feeCC.cont

theorem Mask.feeBound (m : Mask) : ∃ C>0, ∀ x, m.fee x≤C := by
  obtain ⟨C,a,k⟩ := m.feeCC.bound
  exact ⟨C,a,fun x => (le_abs_self _).trans (k x)⟩

theorem Mask.dWeight (m : Mask) (x v : Point) :
    dir m.weight v x=2*m.root x*dir m.root v x := by
  have h := (m.field.gradient x).hasFDerivAt
  have e := congrArg (fun g : Point →L[ℝ] ℝ => g v) (h.mul h).fderiv
  change fderiv ℝ (m.root*m.root) x v=2*m.root x*dir m.root v x
  simp at e
  rw [e,dir];ring

theorem Form.entryBound (A : Form) (v : Point) :
    |A.eval v|≤(|A.xx|+|A.xy|+|A.yy|)*sizeSq v := by
  rw [eval]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_pow,sq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),sizeSq]
  have e := mul_nonneg (abs_nonneg A.xy) (sq_nonneg (|v.1|-|v.2|))
  nlinarith only [e,mul_nonneg (abs_nonneg A.xx) (sq_nonneg v.2),
    mul_nonneg (abs_nonneg A.yy) (sq_nonneg v.1),
    congrArg (fun t => |A.xy| * t) (sq_abs v.1),congrArg (fun t => |A.xy| * t) (sq_abs v.2)]

theorem Mask.secondBound (m : Mask) (x v : Point) :
    |(hess m.weight x).eval v|≤m.fee x*sizeSq v :=
  ((hess m.weight x).entryBound v).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (sizePos _))

#print axioms maxSize
#print axioms dirBound
#print axioms SmoothField.hessBound
#print axioms Mask.good
#print axioms Mask.bounds
#print axioms Mask.feePos
#print axioms Mask.feeCC
#print axioms Mask.feeCont
#print axioms Mask.feeBound
#print axioms Mask.dWeight
#print axioms Form.entryBound
#print axioms Mask.secondBound
end Rhombus
