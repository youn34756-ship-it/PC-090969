import AngleBudget

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem RimConvergence.costInt (l : RimConvergence R φ c) :
    Integrable (Function.uncurry (angleCost c))
      ((volume.restrict angles).prod (volume.restrict (Ioc 0 (1/2)))) := by
  have x := l.rx.2.1.choose_spec.continuous
  have y := l.ry.2.1.choose_spec.continuous
  have k : Continuous (Function.uncurry (angleCost c)) :=
    continuous_const.mul ((((x.comp continuous_snd).abs).mul (continuous_sin.comp continuous_fst)).max
      (((y.comp continuous_snd).abs).mul (continuous_cos.comp continuous_fst)))
  rw [Measure.prod_restrict]
  exact (k.continuousOn.integrableOn_compact
    (show IsCompact (quadrant ×ˢ Once) from isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem RimConvergence.budgetInt (l : RimConvergence R φ c) :
    IntervalIntegrable (budget c) volume 0 (π/2) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr l.costInt.integral_prod_left

theorem RimConvergence.meanBudget (l : RimConvergence R φ c) :
    (∫ θ in (0:ℝ)..π/2, budget c θ) = c.d/2 := by
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  unfold budget
  rw [integral_integral_swap l.costInt]
  have k : (∫ r in Ioc (0:ℝ) (1/2), ∫ θ in angles, angleCost c θ r)
      = ∫ _ in Ioc (0:ℝ) (1/2), c.d := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r i
    have j := kernelIntegral (l.unit _ (oneTurn (Ioc_subset_Icc_self i)))
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)] at j
    simp only [angleCost,angles]
    rw [integral_const_mul,j,mul_one]
  rw [k,setIntegral_const,Real.volume_real_Ioc,max_eq_left (by norm_num),smul_eq_mul]
  ring

theorem RimConvergence.minBudget (l : RimConvergence R φ c)
    (p : 0≤t) (k : (levelCore c t).Nonempty) : 2*π*t≤c.d/2 := by
  obtain ⟨z,i⟩ := k
  rw [←l.meanBudget]
  have h := intervalIntegral.integral_mono_on (by positivity : (0:ℝ)≤π/2)
    (intervalIntegrable_const (c:=4*t)) l.budgetInt (fun θ j => by
      have q := sin_sq_add_cos_sq θ
      rw [←l.budgetEq j]
      have m := l.width p i i (a:=cos θ) (b:=sin θ) (by linarith)
      have n := l.width p i i (a:= -cos θ) (b:=sin θ) (by rw [neg_sq,add_comm,q])
      linarith)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

#print axioms RimConvergence.costInt
#print axioms RimConvergence.budgetInt
#print axioms RimConvergence.meanBudget
#print axioms RimConvergence.minBudget
end Rhombus
