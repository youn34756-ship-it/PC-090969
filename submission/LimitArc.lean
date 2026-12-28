import EnvelopeMass

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {g : ℝ → ℝ}

theorem primitive_sub {f : ℝ → ℝ} (k : Continuous f) {x t : ℝ} (p : x≤t) :
    primitive f t-primitive f x=swept x f t := by
  rw [primitive,primitive,intervalIntegral.integral_interval_sub_left
    (k.intervalIntegrable _ _) (k.intervalIntegrable _ _),intervalIntegral.integral_of_le p]
  rfl

theorem RimConvergence.traced (l : RimConvergence R φ c) {x t : ℝ} (p : x≤t) :
    c.z t=Rhombus.traced x c.d c.X c.Y (c.z x) t := by
  rw [Rhombus.traced,←primitive_sub l.rx.2.1.choose_spec.continuous p,
    ←primitive_sub l.ry.2.1.choose_spec.continuous p]
  unfold Curve.z
  apply Prod.ext <;> dsimp <;> ring

theorem RimConvergence.supported (l : RimConvergence R φ c) (k : Continuous g) (v : ∀ t, 0<g t)
    {x h : ℝ} (p : 0<h) (i : 0≤x) (j : x+h≤1) :
    SupportedArc x h c.d c.X c.Y g (c.z x) (envelope c g) := by
  have m : ∀ᵐ t ∂volume.restrict (arc x h), t∈arc x h :=
    ae_restrict_mem measurableSet_Ioc
  have u := fun t (a : t∈arc x h) => (show t∈Twice from Ioc_subset_Icc_self (arcSub i j a))
  have a (f : ℝ → ℝ) (s : Continuous f) : IntegrableOn f (arc x h) :=
    (s.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have x₀ : x∈Twice := ⟨i,by linarith⟩
  refine ⟨⟨p,a _ l.rx.2.1.choose_spec.continuous,a _ l.ry.2.1.choose_spec.continuous,
      a _ k,a _ (k.inv₀ (fun t => (v t).ne')),Eventually.of_forall v,
      m.mono (fun t b => l.unit t (u _ b))⟩,l.speedGood,?_,envZero c g x₀⟩
  filter_upwards [m] with t b
  intro z w
  rw [←l.traced b.1.le]
  rcases w with rfl|w
  · rw [envZero c g x₀,neg_mul,←mul_neg]
    exact mul_nonneg (v t).le (neg_nonneg.mpr (l.normals (u _ b) x₀))
  exact envSupports w (u _ b)

#print axioms primitive_sub
#print axioms RimConvergence.traced
#print axioms RimConvergence.supported
end Rhombus
