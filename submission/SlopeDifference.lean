import FiniteShift

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


variable {a b x y : ℝ}

def shiftQuotient (g : ℝ → ℝ) (x y h : ℝ) :=
  (swept (x+h) g (y+h)-swept x g y)/h

theorem shiftLimit (k : Continuous g) (p : x≤y) :
    Tendsto (shiftQuotient g x y) (𝓝[>] 0) (𝓝 (g y-g x)) := by
  have d (s) : HasDerivAt (primitive g) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable _ _)
      k.stronglyMeasurable.stronglyMeasurableAtFilter k.continuousAt
  apply ((d y).tendsto_slope_zero_right.sub (d x).tendsto_slope_zero_right).congr'
  refine Eventually.of_forall fun h => ?_
  dsimp only
  rw [shiftQuotient,←primitive_sub k p,←primitive_sub k (add_le_add_left p h),
    smul_eq_mul,smul_eq_mul]
  ring

theorem rightPower (n : ℕ) (p : 0<n) :
    Tendsto (fun x : ℝ => x^n) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have w : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [zero_pow p.ne'] using w.pow n
  filter_upwards [eventually_mem_nhdsWithin] with x h
  exact pow_pos (show (0:ℝ)<x from h) n

def smallDeficit (c : Curve) (a b : ℝ) :=
  ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), swept a (deficit c r) b ≤ C*r^3

theorem RimConvergence.slopeDifference (l : RimConvergence R φ c)
    (i : 0≤a) (j : b≤1) (u : a≤x) (v : x≤y) (w : y<b)
    (h : smallDeficit c a b) : c.g y=c.g x := by
  obtain ⟨C,f⟩ := h
  obtain ⟨K,_,m⟩ := l.finiteShift
  have k := (shiftLimit l.gCont v).abs.comp (rightPower 3 (by norm_num))
  have d : Tendsto (fun t : ℝ => (2*C+(y-x)*K)*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (2*C+(y-x)*K)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto k d
  have n := (tendsto_nhdsWithin_iff.mp (rightPower 3 (by norm_num))).1
  filter_upwards [eventually_mem_nhdsWithin,(rightPower 2 (by norm_num)).eventually f,
    n.eventually (gt_mem_nhds (sub_pos.mpr w))] with t p e q
  change 0<t at p
  change t^3<b-y at q
  change |shiftQuotient c.g x y (t^3)|≤_
  rw [shiftQuotient,abs_div,abs_of_pos (by positivity : 0<t^3),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<t^2 by positivity)
  have z := m a b x y (t^3) (t^2) i j u v (by positivity) (by linarith) (by positivity)
  linarith only [z,e]

#print axioms shiftLimit
#print axioms rightPower
#print axioms RimConvergence.slopeDifference
end Rhombus
