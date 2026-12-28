import SmoothPlate

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open scoped ContDiff
variable {u : Point → ℝ} {x y z : Point} {a b d t : ℝ}


theorem SmoothField.second (k : SmoothField u) (v w z : Point) :
    dir (dir u v) w z=fderiv ℝ (fderiv ℝ u) z w v := by
  have d := (k.diff.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have h := d.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have e := congrArg (fun g : Point →L[ℝ] ℝ => g w) h.fderiv
  simp at e;exact e

theorem SmoothField.mixed (k : SmoothField u) (v w z : Point) :
    dir (dir u v) w z=dir (dir u w) v z := by
  rw [k.second,k.second]
  exact (k.diff.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem SmoothField.energyCont (k : SmoothField u) :
    Continuous (fun z => (hess u z).nuclear) := by
  have a := ((k.dirField ex).dirField ex).diff.continuous
  have b := ((k.dirField ex).dirField ey).diff.continuous
  have d := ((k.dirField ey).dirField ey).diff.continuous
  simp only [Form.maxNorm,Form.rad,Form.tr,hess]
  exact (a.add d).abs.max (Real.continuous_sqrt.comp
    (((a.sub d).pow 2).add (continuous_const.mul (b.pow 2))))

theorem energySupport (u : Point → ℝ) :
    Function.support (fun z => (hess u z).nuclear) ⊆ tsupport u := by
  intro z h
  by_contra i
  have d (v : Point) : z∉tsupport (dir u v) :=
    fun j => i (tsupport_fderiv_subset ℝ
      (tsupport_comp_subset (g:=fun f : Point →L[ℝ] ℝ => f v) rfl _ j))
  apply h
  have w (v x : Point) : dir (dir u v) x z=0 := by
    rw [dir,fderiv_of_notMem_tsupport _ (d v)]
    rfl
  simp [Form.maxNorm,Form.rad,Form.tr,hess,w]

theorem SmoothField.energyInt (k : SmoothField u) :
    Integrable (fun z => (hess u z).nuclear) :=
  k.energyCont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact k.compact (energySupport u))

theorem TestVelocity.energyOnPlate (h : TestVelocity u) :
    energy u=∫ z in omega, (hess u z).nuclear := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun z i => Classical.byContradiction (fun w => i (h.support (energySupport u w)))

theorem SmoothField.zeroIntegral (k : SmoothField u) (v : Point) : (∫ z, dir u v z)=0 := by
  let inst : Measure.IsAddHaarMeasure (volume : Measure Point) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  have a := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=v) (f:=fun _ => (1:ℝ)) (g:=u) (by simp)
    (by simp only [one_mul];exact (k.dirField v).int) (by simpa using k.int)
    (fun _ _ => differentiableAt_const _) (fun _ _ => k.gradient _)
  simpa [dir] using a

theorem SmoothField.traceZero (k : SmoothField u) : (∫ z, (hess u z).tr)=0 := by
  simp only [hess,Form.tr]
  rw [integral_add ((k.dirField ex).dirField ex).int ((k.dirField ey).dirField ey).int,
    (k.dirField ex).zeroIntegral,(k.dirField ey).zeroIntegral,add_zero]

#print axioms SmoothField.second
#print axioms SmoothField.mixed
#print axioms SmoothField.energyCont
#print axioms energySupport
#print axioms SmoothField.energyInt
#print axioms TestVelocity.energyOnPlate
#print axioms SmoothField.zeroIntegral
#print axioms SmoothField.traceZero
end Rhombus
