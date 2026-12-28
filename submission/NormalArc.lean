import CenteredArc

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {a b : ℝ → ℝ} {x h : ℝ}

theorem unitVariance (p : 0<h) (u : IntegrableOn a (arc x h)) (v : IntegrableOn b (arc x h))
    (w : ∀ᵐ t ∂volume.restrict (arc x h), a t^2+b t^2=1) :
    IntegrableOn (fluctuation a x h) (arc x h) ∧
    (∫ t in arc x h, fluctuation a x h t) ≤ h*(1-(arcMean a x h^2+arcMean b x h^2)) := by
  let m := arcMean a x h
  let n := arcMean b x h
  let l := fun t => 2*m*a t + 2*n*b t
  have i : IntegrableOn l (arc x h) := (u.const_mul _).add (v.const_mul _)
  have r : IntegrableOn (fun t => (1+m^2+n^2)-l t) (arc x h) :=
    (constArcInt _ _ _).sub i
  have s : fluctuation a x h ≤ᵐ[volume.restrict (arc x h)] (fun t => (1+m^2+n^2)-l t) := by
    filter_upwards [w] with t e
    change (a t-m)^2 ≤ 1+m^2+n^2-(2*m*a t+2*n*b t)
    linarith [sq_nonneg (b t-n)]
  have d : IntegrableOn (fluctuation a x h) (arc x h) := by
    apply r.mono' ((u.aestronglyMeasurable.sub (aestronglyMeasurable_const (b:=m))).pow 2)
    filter_upwards [s] with t e
    change ‖fluctuation a x h t‖ ≤ _
    rwa [Real.norm_eq_abs,abs_of_nonneg (by unfold fluctuation;positivity : 0≤fluctuation a x h t)]
  refine ⟨d,(integral_mono_ae d r s).trans ?_⟩
  rw [integral_sub (constArcInt _ _ _) i,arcConst p]
  unfold l m n
  rw [integral_add (u.const_mul _) (v.const_mul _),integral_const_mul,integral_const_mul,
    arcIntegral p a,arcIntegral p b]
  exact le_of_eq (by ring)

#print axioms unitVariance
end Rhombus
