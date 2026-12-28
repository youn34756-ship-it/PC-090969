import CenteredNormal

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def reciprocal (g : ℝ → ℝ) (t : ℝ) := (g t)⁻¹
def tilt (x h : ℝ) (X g : ℝ → ℝ) := arcMean X x h/arcMean (reciprocal g) x h
def residual (x h : ℝ) (X g : ℝ → ℝ) (t : ℝ) :=
  X t - reciprocal g t * tilt x h X g

structure ArcFrame (x h : ℝ) (X Y g : ℝ → ℝ) : Prop where
  pos : 0<h
  xi : IntegrableOn X (arc x h)
  yi : IntegrableOn Y (arc x h)
  gi : IntegrableOn g (arc x h)
  bi : IntegrableOn (reciprocal g) (arc x h)
  gp : ∀ᵐ t ∂volume.restrict (arc x h), 0<g t
  unit : ∀ᵐ t ∂volume.restrict (arc x h), X t^2+Y t^2=1

variable {x h : ℝ} {X Y g : ℝ → ℝ}

theorem positiveMean {f : ℝ → ℝ} (p : 0<h) (i : IntegrableOn f (arc x h))
    (v : ∀ᵐ t ∂volume.restrict (arc x h), 0<f t) : 0<arcMean f x h := by
  let μ := volume.restrict (arc x h)
  have k : μ univ ≠ 0 := by
    simp only [μ,Measure.restrict_apply_univ,arc,Real.volume_Ioc,add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr p).ne'
  apply div_pos _ p
  apply lt_of_le_of_ne (integral_nonneg_of_ae (v.mono fun _ u => u.le))
  intro z
  have t := (integral_eq_zero_iff_of_nonneg_ae (v.mono fun _ u => u.le) i).mp z.symm
  have r : ∀ᵐ _a ∂μ, False := by
    filter_upwards [v,t] with a e d
    exact e.ne' d
  simp [ae_iff,k] at r

theorem ArcFrame.bp (r : ArcFrame x h X Y g) : 0<arcMean (reciprocal g) x h :=
  positiveMean r.pos r.bi (r.gp.mono fun _ t => inv_pos.mpr t)

theorem ArcFrame.ap (r : ArcFrame x h X Y g) : 0<arcMean g x h :=
  positiveMean r.pos r.gi r.gp

theorem ArcFrame.centered (r : ArcFrame x h X Y g) :
    Centered x h (residual x h X g) (residual x h Y g) := by
  have a (F : ℝ → ℝ) (i : IntegrableOn F (arc x h)) :
      (∫ t in arc x h, residual x h F g t)=0 := by
    rw [show residual x h F g=(fun t => F t-reciprocal g t*tilt x h F g) from rfl,
      integral_sub i (r.bi.mul_const _),integral_mul_const,arcIntegral r.pos F,
      arcIntegral r.pos (reciprocal g),tilt,mul_assoc,mul_div_cancel₀ _ r.bp.ne',sub_self]
  exact ⟨r.pos,r.xi.sub (r.bi.mul_const _),r.yi.sub (r.bi.mul_const _),a X r.xi,a Y r.yi⟩

#print axioms positiveMean
#print axioms ArcFrame.bp
#print axioms ArcFrame.ap
#print axioms ArcFrame.centered
end Rhombus
