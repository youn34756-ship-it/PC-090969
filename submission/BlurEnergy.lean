import Blur

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

theorem SmoothField.reflectSecond (k : SmoothField ψ) (x v y : Point) :
    dir (dir (reflected ψ x) v) v y=dir (dir ψ v) v (x-y) := by
  rw [k.reflectDir]
  change fderiv ℝ (fun z => -reflected (dir ψ v) x z) y v=_
  rw [fderiv_fun_neg]
  change -dir (reflected (dir ψ v) x) v y=_
  rw [(k.dirField v).reflectDir,neg_neg]

theorem PlateFunction.blurHess (i : PlateFunction u) (k : SmoothField ψ) (v x : Point) :
    (hess (blur u ψ) x).eval v=∫ y, u y*dir (dir (reflected ψ x) v) v y := by
  rw [(i.blurField k).evalHess,i.blurDir k,i.blurDir (k.dirField _)]
  simp only [k.reflectSecond]
  rfl

def rimSpread (c : Curve) (ψ : Point → ℝ) (x : Point) :=
  boundaryWeight c (reflected ψ x)

theorem RimConvergence.rimSpreadInt (l : RimConvergence R φ c) (k : SmoothField ψ) :
    Integrable (rimSpread c ψ) ∧ (∫ x, rimSpread c ψ x)=mass ψ := by
  let f := fun s x => c.d*c.g s*ψ (x-c.z s)
  have m : Continuous (Function.uncurry f) :=
    (continuous_const.mul (l.gCont.comp continuous_fst)).mul
      (k.diff.continuous.comp (continuous_snd.sub (l.cont.comp continuous_fst)))
  have i : Integrable (Function.uncurry f)
      ((volume.restrict (Ico (0:ℝ) (1/2))).prod volume) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun s => (k.int.comp_sub_right (c.z s)).const_mul (c.d*c.g s)),?_⟩
    simp only [Function.uncurry,f,norm_mul,integral_const_mul,
      integral_sub_right_eq_self (fun x => ‖ψ x‖)]
    have d : Continuous (fun s => ‖c.d‖*‖c.g s‖*(∫ x, ‖ψ x‖)) :=
      (continuous_const.mul l.gCont.norm).mul continuous_const
    exact (d.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  refine ⟨i.integral_prod_right,?_⟩
  change (∫ x, ∫ s in Ico (0:ℝ) (1/2), f s x)=_
  rw [←integral_integral_swap i]
  simp only [f,integral_const_mul,integral_sub_right_eq_self,integral_mul_const]
  have e := l.boundaryCost
  simp only [boundaryWeight,mul_one,integral_const_mul] at e
  unfold mass
  linear_combination (∫ x, ψ x)*e

theorem RimConvergence.blurEnergy (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) : energy (blur (envelope c c.g) ψ) ≤ 2*mass ψ := by
  have i := l.cap.blurField k
  obtain ⟨m,e⟩ := l.rimSpreadInt k
  have j : Integrable (fun x => (hess (blur (envelope c c.g) ψ) x).tr) :=
    ((i.dirField ex).dirField ex).int.add ((i.dirField ey).dirField ey).int
  have w := integral_mono i.energyInt ((m.const_mul 2).sub j)
    (fun x => l.localEnergy (k.reflectField x) (fun _ => p _) _ (fun v => l.cap.blurHess k v x))
  simpa only [energy,Pi.sub_apply,integral_sub (m.const_mul 2) j,i.traceZero,sub_zero,
    integral_const_mul,e] using w

#print axioms SmoothField.reflectSecond
#print axioms PlateFunction.blurHess
#print axioms RimConvergence.rimSpreadInt
#print axioms RimConvergence.blurEnergy
end Rhombus
