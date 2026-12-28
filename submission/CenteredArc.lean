import RimPath
import Oscillation

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {g : ℝ → ℝ} {x h : ℝ}

theorem centerVariance (p : 0<h) (u : IntegrableOn g (arc x h)) (a : ℝ)
    (v : IntegrableOn (fun t => (g t-a)^2) (arc x h)) :
    IntegrableOn (fluctuation g x h) (arc x h) ∧
    (∫ t in arc x h, fluctuation g x h t) ≤ ∫ t in arc x h, (g t-a)^2 := by
  let m := arcMean g x h
  have e : fluctuation g x h = fun t => (g t-a)^2+(2*(a-m)*g t)+(m^2-a^2) := by
    funext t
    unfold fluctuation m
    ring
  have w : IntegrableOn (fun t => (g t-a)^2+2*(a-m)*g t) (arc x h) :=
    v.add (u.const_mul _)
  rw [e]
  refine ⟨w.add (constArcInt _ _ _),?_⟩
  rw [integral_add w (constArcInt _ _ _),integral_add v (u.const_mul _),
    integral_const_mul,arcIntegral p g,arcConst p]
  unfold m
  linarith [mul_nonneg p.le (sq_nonneg (a-arcMean g x h))]

theorem logarithmArc (p : 0<h) (a : IntegrableOn g (arc x h))
    (b : IntegrableOn (fun t => (g t)⁻¹) (arc x h))
    (c : IntegrableOn (fun t => Real.log (g t)) (arc x h))
    (u : ∀ᵐ t ∂volume.restrict (arc x h), 0<g t)
    (q : 0<arcMean g x h) :
    let f := fun t => Real.log (g t)
    IntegrableOn (fluctuation f x h) (arc x h) ∧
    (∫ t in arc x h, fluctuation f x h t) ≤
      h*(arcMean g x h*arcMean (fun t => (g t)⁻¹) x h-1) := by
  let m := arcMean g x h
  let f := fun t => (Real.log (g t)-Real.log m)^2
  let l := fun t => m⁻¹*g t+m*(g t)⁻¹
  have i : IntegrableOn l (arc x h) := (a.const_mul _).add (b.const_mul _)
  have j : IntegrableOn (fun t => l t-2) (arc x h) := i.sub (constArcInt x h 2)
  have r : f ≤ᵐ[volume.restrict (arc x h)] (fun t => l t-2) := by
    filter_upwards [u] with t z
    simpa only [div_eq_mul_inv,mul_comm (g t),f,l,m] using logarithm _ _ z q
  have d : IntegrableOn f (arc x h) := by
    apply j.mono' ((c.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
    filter_upwards [r] with t z
    change ‖f t‖ ≤ l t-2
    rwa [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity : 0≤f t)]
  obtain ⟨k,s⟩ := centerVariance p c (Real.log m) d
  refine ⟨k,(s.trans (integral_mono_ae d j r)).trans ?_⟩
  rw [integral_sub i (constArcInt _ _ 2),arcConst p]
  unfold l m
  rw [integral_add (a.const_mul _) (b.const_mul _),integral_const_mul,integral_const_mul,
    arcIntegral p g,arcIntegral p (fun t => (g t)⁻¹)]
  exact le_of_eq (by field_simp;ring)

#print axioms centerVariance
#print axioms logarithmArc
end Rhombus
