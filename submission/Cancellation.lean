import PositiveForm

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {A B : Form}

theorem Form.positive.radBound (p : A.positive) (q : B.positive) :
    (A.minus B).rad^2+4*A.mix B≤(A.tr+B.tr)^2 := by
  unfold rad
  rw [Real.sq_sqrt (by positivity)]
  simp only [Form.tr,minus,Form.mix]
  linear_combination 4*p.det+4*q.det

theorem Form.positive.normBound (p : A.positive) (q : B.positive) :
    (A.minus B).nuclear^2+4*A.mix B≤(A.tr+B.tr)^2 := by
  rw [maxNorm]
  rcases le_total |(A.minus B).tr| (A.minus B).rad with e|e
  · rw [max_eq_right e]
    exact p.radBound q
  rw [max_eq_left e,sq_abs,show (A.minus B).tr=A.tr-B.tr by simp [Form.tr,minus];ring]
  linear_combination 4*p.mixLe q

def Form.slack (A B : Form) := A.tr+B.tr-(A.minus B).nuclear

theorem Form.positive.cancel (p : A.positive) (q : B.positive) :
    2*A.mix B≤(A.tr+B.tr)*A.slack B := by
  unfold Form.slack
  linear_combination (p.normBound q)/2+
    (neg_nonpos.mpr (sq_nonneg (A.tr+B.tr-(A.minus B).nuclear)))/2

theorem Form.positive.slack (p : A.positive) (q : B.positive) : 0≤A.slack B := by
  have e := p.normBound q
  unfold Form.slack
  nlinarith [p.tr,q.tr,p.mix q]

theorem Form.positive.control (p : A.positive) (q : B.positive) {M : ℝ}
    (h : A.tr+B.tr≤M) : 2*A.mix B ≤ M*A.slack B :=
  (p.cancel q).trans (mul_le_mul_of_nonneg_right h (p.slack q))

#print axioms Form.positive.radBound
#print axioms Form.positive.normBound
#print axioms Form.positive.cancel
#print axioms Form.positive.slack
#print axioms Form.positive.control
end Rhombus
