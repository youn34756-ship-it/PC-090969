import RayGap

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

theorem hatIntegral (a : 0<h) : (∫ t in Icc (-h) h, h-|t|)=h^2 := by
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc,←intervalIntegral.integral_of_le (by linarith)]
  have c : Continuous (fun t : ℝ => h-|t|) := by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have i : (∫ t in -h..0, h-|t|)=∫ t in -h..0,h+t := by
    apply intervalIntegral.integral_congr
    intro t j
    rw [uIcc_of_le (by linarith)] at j
    dsimp only
    rw [abs_of_nonpos j.2,sub_neg_eq_add]
  have j : (∫ t in 0..h, h-|t|)=∫ t in 0..h,h-t := by
    apply intervalIntegral.integral_congr
    intro t j
    rw [uIcc_of_le a.le] at j
    dsimp only
    rw [abs_of_nonneg j.1]
  rw [i,j,intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,integral_id]
  simp only [smul_eq_mul]
  ring

def density (c : Curve) (v : Point) (F : ℝ → ℝ) (s : ℝ) :=
  c.d*c.g s*(dotN c v s)^2*F s

theorem RimConvergence.densityCont (l : RimConvergence R φ c) (v : Point) (f : Continuous F) :
    Continuous (density c v F) :=
  ((continuous_const.mul l.gCont).mul ((l.dotCont v).pow 2)).mul f

theorem RimConvergence.gapCont (l : RimConvergence R φ c) (v : Point) (h : ℝ) :
    Continuous (gapAt c v h) :=
  continuous_const.max (((l.cap.cont.comp (continuous_id.add continuous_const)).add
    (l.cap.cont.comp (continuous_id.add continuous_const))).sub (continuous_const.mul l.cap.cont))

theorem RimConvergence.windowInt (_l : RimConvergence R φ c) (v : Point) (h : ℝ)
    {u : Point → ℝ} (i : Continuous u) : IntegrableOn u (window c v h) :=
  (i.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (show window c v h⊆Once ×ˢ Icc (-h) h from fun _ j => ⟨Ico_subset_Icc_self j.1.1,j.2⟩)

theorem RimConvergence.rayIntegral (l : RimConvergence R φ c) (a : 0<h)
    (i : Continuous ψ) (p : ∀ x, 0≤ψ x) (f : Continuous F)
    (e : ∀ x∈window c v h, ψ (ray c v x)≤F x.1) :
    (∫ x in ray c v '' window c v h, gapAt c v h x*ψ x)≤
    (∫ s in Ico (0:ℝ) (1/2) ∩ {s|0<dotN c v s}, density c v F s)*h^2 := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure Point) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (l.windowMeas v h)
    (fun x _ => (l.rayDiff v x).hasFDerivWithinAt) (l.rayInj v h)]
  simp only [rayDet,abs_neg,smul_eq_mul]
  rw [←hatIntegral a,←setIntegral_prod_mul]
  apply setIntegral_mono_on (l.windowInt _ _ ((continuous_const.mul
    ((l.dotCont v).comp continuous_fst)).abs.mul (((l.gapCont v h).mul i).comp (l.rayCont v))))
    (l.windowInt _ _ (((l.densityCont v f).comp continuous_fst).mul
      (continuous_const.sub continuous_snd.abs))) (l.windowMeas v h)
  intro x j
  have m : 0<dotN c v x.1 := j.1.2
  have n := mul_pos l.speedGood m
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,abs_of_pos n]
  have k := l.onWindow a j
  apply (mul_le_mul_of_nonneg_left (mul_le_mul k (e x j) (p _) ((le_max_left _ _).trans k))
    n.le).trans
  unfold density
  exact le_of_eq (by ring)

#print axioms hatIntegral
#print axioms RimConvergence.densityCont
#print axioms RimConvergence.gapCont
#print axioms RimConvergence.windowInt
#print axioms RimConvergence.rayIntegral
end Rhombus
