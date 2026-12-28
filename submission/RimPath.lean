import RimFTC

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {X Y : ℕ → ℝ → ℝ} {a b : ℝ → ℝ} {φ : ℕ → ℕ}

theorem RimField.uniform (r : RimField X φ a) (h : RimHyp X) :
    TendstoUniformlyOn (fun j => primitive (X (φ j))) (primitive a) atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [r.1.2.2.1.eventually (gt_mem_nhds e)] with j t
  intro x p
  have s : Ioc (0:ℝ) x ⊆ Rim := Ioc_subset_Ioc le_rfl p.2
  have k : IntegrableOn (X (φ j)) Rim := by
    obtain ⟨_,_,_,_,f⟩ := h.1
    exact f.ints _
  rw [Real.dist_eq,abs_sub_comm,primitive,primitive,intervalIntegral.integral_of_le p.1,
    intervalIntegral.integral_of_le p.1,←integral_sub (k.mono_set s) (r.1.2.1.mono_set s)]
  exact lt_of_le_of_lt (abs_integral_le_integral_abs.trans
    (setIntegral_mono_set (k.sub r.1.2.1).abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall s))) t

theorem RimField.derivative (r : RimField X φ a) (t : ℝ) :
    HasDerivAt (primitive a) (a t) t := by
  have c := r.2.1.choose_spec.continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

def path (a b : ℝ → ℝ) (t : ℝ) := (-primitive b t, primitive a t)

theorem pathRegular (u : RimField X φ a) (v : RimField Y φ b)
    (p : ∀ j, ∀ᵐ t ∂volume.restrict Rim, X j t ^ 2 + Y j t ^ 2 = 1) :
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (path a b) (-b t,a t) t ∧ (-b t)^2+(a t)^2=1 := by
  intro t h
  exact ⟨(v.derivative t).neg.prodMk (u.derivative t),by
    rw [neg_sq,add_comm];exact unitNormal u v p t h⟩

#print axioms RimField.uniform
#print axioms RimField.derivative
#print axioms pathRegular
end Rhombus
