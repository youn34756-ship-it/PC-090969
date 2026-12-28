import MixIntegral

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
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}
variable {K : NNReal} {δ : ℝ}

theorem UnitKernel.meanField (k : UnitKernel ψ) (h : ℝ) : SmoothField (squareAvg h ψ) :=
  (k.toSmoothField.sweepField _).sweepField _

theorem UnitKernel.meanPos (k : UnitKernel ψ) (h : ℝ) (x : Point) : 0≤squareAvg h ψ x :=
  sweepNonneg (sweepNonneg k.pos _) _ x

theorem UnitKernel.center (k : UnitKernel ψ) (a : 0<h) (d : fitsScale ψ (h^2))
    (i : h≤1/4) (b : ‖x‖≤h/2) : 4*h^2*squareAvg h ψ x=1 := by
  rw [squareIntegral a k.diff.continuous,←k.unit]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y n
  by_contra e
  apply n
  rw [sqBoxMem,dist_eq_norm]
  apply (norm_sub_le y x).trans
  nlinarith [kernelRadius d e]

theorem UnitKernel.away (k : UnitKernel ψ) (a : 0<h) (d : fitsScale ψ (h^2))
    (i : h≤1/4) (b : 2*h<‖x‖) : squareAvg h ψ x=0 := by
  apply mul_left_cancel₀ (by positivity : 4*h^2≠0)
  rw [squareIntegral a k.diff.continuous,mul_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y r
  by_contra e
  have v := sqBoxMem.mp r
  rw [dist_comm,dist_eq_norm] at v
  nlinarith [kernelRadius d e,norm_sub_norm_le x y]

theorem RimConvergence.nearNormal (l : RimConvergence R φ c) :
    ∃ L>0, ∀ s∈Twice, ∀ t∈Twice, sizeSq (normalV c s-normalV c t)≤
        L*(dist (c.z s) (c.z t))^2 := by
  obtain ⟨L,p,e⟩ := l.normalLip
  refine ⟨L^2,by positivity,fun s i t j => ?_⟩
  have q := pow_le_pow_left₀ (by positivity) (e s i t j) 2
  rw [add_sq,sq_abs,sq_abs,mul_pow] at q
  simp only [normalV,sizeSq,Prod.fst_sub,Prod.snd_sub]
  linarith only [q,mul_nonneg (abs_nonneg (c.X s-c.X t)) (abs_nonneg (c.Y s-c.Y t))]

theorem RimConvergence.mixLower (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ y, 0≤ψ y) (i : A.positive) (v x : Point)
    (q : ∀ t∈Once, ψ (x-c.z t)≠0 → sizeSq (v-normalV c t)≤C) :
    (A.eval v-2*A.tr*C)*(Outer c ψ x).tr ≤ 2*(Outer c ψ x).mix A := by
  rw [l.outerTrace k,l.mixOuter k,lay,←integral_const_mul,←integral_const_mul]
  have a := l.layInt l.lineCont k.diff.continuous x
  have b : Continuous (fun t => A.eval (normalV c t)) := by
    exact (show Continuous A.eval by unfold Form.eval;fun_prop).comp l.normalCont
  apply setIntegral_mono_on (a.const_mul _)
    ((((l.lineCont.mul (k.diff.continuous.comp (continuous_const.sub l.cont))).mul
      b).continuousOn.integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc
  intro t h
  by_cases e : ψ (x-c.z t)=0
  · simp [e]
  have m := i.shifted v (normalV c t)
  have n := mul_nonneg (mul_pos l.speedGood (c.gpos t)).le (p (x-c.z t))
  have r : A.eval v-2*A.tr*C≤2*A.eval (normalV c t) := by
    linarith only [m,mul_le_mul_of_nonneg_left (q t h e) i.tr]
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,lineWeight]
  linarith only [mul_le_mul_of_nonneg_right r n]

#print axioms UnitKernel.meanField
#print axioms UnitKernel.meanPos
#print axioms UnitKernel.center
#print axioms UnitKernel.away
#print axioms RimConvergence.nearNormal
#print axioms RimConvergence.mixLower
end Rhombus
