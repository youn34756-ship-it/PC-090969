import ChordWork

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u : Point → ℝ}

theorem SupportedArc.cutBound (r : SupportedArc x h d X Y g o u)
    (f : PlateFunction u) (k : retained x h d X Y g o u) :
    optimum*(d*h)*defect x h X Y g ≤ 512*(d*h)^2*devSize x h X Y g+
      arcMean (reciprocal g) x h*(optimum-mass u) := by
  have i := r.volumeLoss f
  have j := mul_le_mul_of_nonneg_left (r.cutWork f k) r.bp.le
  rw [←mul_assoc, mul_add (arcMean (reciprocal g) x h*optimum),
    mul_assoc (arcMean (reciprocal g) x h) optimum (_/_),
    ←mul_div_assoc, mul_div_cancel₀ _ r.bp.ne'] at j
  unfold defect
  linarith only [i,j]

theorem absorbProduct {P L D Q B ξ : ℝ} (p : 0<P) (l : 0<L)
    (b : P*L*D ≤ 512*L^2*Q+B*ξ) (q : Q^2≤2*D) :
    P*L*D ≤ (2*512^2/P)*L^3+2*B*ξ := by
  apply le_of_mul_le_mul_left _ p
  rw [mul_add,←mul_assoc P (_/P), mul_div_cancel₀ _ p.ne']
  have v := mul_le_mul_of_nonneg_left b p.le
  have t := mul_le_mul_of_nonneg_left q (show 0≤P^2*L by positivity)
  have y := mul_nonneg l.le (sq_nonneg (P*Q-2*512*L))
  linarith only [t,v,y]

def oscConstant (m M B : ℝ) :=
  ((2*512^2/optimum)*M^3+2*B)/(optimum*m)

theorem SupportedArc.oscillation (r : SupportedArc x h d X Y g o u)
    (f : PlateFunction u) (k : retained x h d X Y g o u)
    {m M B : ℝ} (p : 0<m) (l : m≤d) (t : d≤M) (b : arcMean (reciprocal g) x h≤B)
    (v : mass u≤optimum) :
    h*defect x h X Y g ≤ oscConstant m M B*(h^3+(optimum-mass u)) := by
  have a := optimum_pos
  have i := r.pos
  have j := r.speed
  have w := r.bp.trans_le b
  have e := j.trans_le t
  have s := sub_nonneg.mpr v
  have q := absorbProduct a (mul_pos j i) (r.cutBound f k) r.absorbSize
  rw [mul_pow] at q
  unfold oscConstant
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos a p)]
  apply le_trans _ (le_trans q _)
  · rw [show h*defect x h X Y g*(optimum*m)=optimum*(m*h)*defect x h X Y g by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right l i.le) a.le) r.defectPos
  have j₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le t 3)
    (show 0≤(2*512^2/optimum)*h^3 by positivity)
  have j₂ := mul_le_mul_of_nonneg_right b s
  linarith only [j₁,j₂,show 0≤B*h^3 by positivity,
    show 0≤(2*512^2/optimum)*M^3*(optimum-mass u) by positivity]

#print axioms SupportedArc.cutBound
#print axioms absorbProduct
#print axioms SupportedArc.oscillation
end Rhombus
