import ExitEstimate

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

def stepTwo (u : Point → ℝ) (v : Point) (h : ℝ) (x : Point) :=
  u (x+h • v)+u (x+(-h) • v)-2*u x

theorem SmoothField.lineDer (k : SmoothField ψ) (x v : Point) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ψ (x+r • v)) (dir ψ v (x+t • v)) t := by
  have d : HasDerivAt (fun r : ℝ => x+r • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (k.gradient _).hasFDerivAt.comp_hasDerivAt t d

theorem SmoothField.stepValue (k : SmoothField ψ) (a : 0<h) (x v : Point) :
    ∃ t, |t|≤h ∧ stepTwo ψ v h x=h^2*dir (dir ψ v) v (x+t • v) := by
  let f := fun r : ℝ => ψ (x+r • v)-ψ (x+(r-h) • v)
  have d (r : ℝ) : HasDerivAt f (dir ψ v (x+r • v)-dir ψ v (x+(r-h) • v)) r := by
    have p := (k.lineDer x v (r-h)).comp r ((hasDerivAt_id' r).sub_const h)
    rw [mul_one] at p
    exact (k.lineDer x v r).sub p
  obtain ⟨s,i,e⟩ := exists_deriv_eq_slope f a
    (fun r _ => (d r).continuousAt.continuousWithinAt)
    (fun r _ => (d r).differentiableAt.differentiableWithinAt)
  have m := (k.dirField v).lineDer x v
  obtain ⟨t,j,b⟩ := exists_deriv_eq_slope _ (show s-h<s by linarith)
    (fun r _ => (m r).continuousAt.continuousWithinAt)
    (fun r _ => (m r).differentiableAt.differentiableWithinAt)
  refine ⟨t,abs_le.mpr ⟨by linarith [i.1,j.1],by linarith [i.2,j.2]⟩,?_⟩
  rw [(d s).deriv,sub_zero,eq_div_iff a.ne'] at e
  rw [(m t).deriv,show s-(s-h)=h by ring,eq_div_iff a.ne'] at b
  simp only [f,sub_self,zero_smul,add_zero,zero_sub] at e
  unfold stepTwo
  linear_combination -e-h*b

#print axioms SmoothField.lineDer
#print axioms SmoothField.stepValue
end Rhombus
