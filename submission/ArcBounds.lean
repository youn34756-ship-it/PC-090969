import ArcFrame

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h : ℝ} {X Y g : ℝ → ℝ}
def defect (x h : ℝ) (X Y g : ℝ → ℝ) :=
  arcMean g x h*arcMean (reciprocal g) x h-(arcMean X x h^2+arcMean Y x h^2)

def devSize (x h : ℝ) (X Y g : ℝ → ℝ) :=
  arcMean (taxicab (residual x h X g) (residual x h Y g)) x h

theorem ArcFrame.amgm (r : ArcFrame x h X Y g) :
    1≤arcMean g x h*arcMean (reciprocal g) x h := by
  let z := arcMean g x h
  have v : (∫ _ in arc x h, 2*z) ≤ ∫ t in arc x h, g t + reciprocal g t*z^2 := by
    apply integral_mono_ae (constArcInt _ _ _) (r.gi.add (r.bi.mul_const _))
    filter_upwards [r.gp] with t p
    change 2*z ≤ g t+(g t)⁻¹*z^2
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,←mul_assoc (g t) (g t)⁻¹,mul_inv_cancel₀ p.ne']
    nlinarith [sq_nonneg (z-g t)]
  rw [arcConst r.pos,integral_add r.gi (r.bi.mul_const _),integral_mul_const,
    arcIntegral r.pos (reciprocal g),arcIntegral r.pos g] at v
  apply le_of_mul_le_mul_left _ (mul_pos r.pos r.ap)
  unfold z at v
  linarith

theorem ArcFrame.unitMean (r : ArcFrame x h X Y g) :
    arcMean X x h^2+arcMean Y x h^2 ≤ 1 := by
  obtain ⟨_,t⟩ := unitVariance r.pos r.xi r.yi r.unit
  have l : 0 ≤ h*(1-(arcMean X x h^2+arcMean Y x h^2)) :=
    (integral_nonneg fun _ => sq_nonneg _).trans t
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right l r.pos)

theorem ArcFrame.sizePos (r : ArcFrame x h X Y g) : 0 ≤ devSize x h X Y g :=
  div_nonneg (integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) r.pos.le

theorem ArcFrame.defectPos (r : ArcFrame x h X Y g) : 0 ≤ defect x h X Y g :=
  sub_nonneg.mpr (r.unitMean.trans r.amgm)

theorem youngAxis {g : ℝ} (p : 0<g) (x w a : ℝ) :
    2*a*|x-g⁻¹*w| ≤ g*x^2-2*x*w+g⁻¹*(w^2+a^2) := by
  have k := sq_nonneg (g*|x-g⁻¹*w|-a)
  rw [sub_sq,mul_pow,sq_abs,show g^2*(x-g⁻¹*w)^2=(g*x-w)^2 by
    rw [←mul_pow,mul_sub,mul_inv_cancel_left₀ p.ne']] at k
  apply le_of_mul_le_mul_left _ p
  rw [mul_add,←mul_assoc g g⁻¹,mul_inv_cancel₀ p.ne']
  linarith

#print axioms ArcFrame.amgm
#print axioms ArcFrame.unitMean
#print axioms ArcFrame.sizePos
#print axioms ArcFrame.defectPos
#print axioms youngAxis
end Rhombus
