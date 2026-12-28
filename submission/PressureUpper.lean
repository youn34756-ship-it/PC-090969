import BlurEnergy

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

theorem tinyKernel (a : 0<h) :
    ∃ ψ, SmoothField ψ ∧ fitsScale ψ h ∧ (∀ x, 0≤ψ x) ∧ 0<mass ψ := by
  let U : Set Point := {z | |z.1|+2*|z.2|<2*h}
  have o : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have i : (0:Point)∈U := by simp [U,a]
  obtain ⟨ψ,w,j,k,m,e⟩ := exists_contDiff_tsupport_subset (n:=⊤) (o.mem_nhds i)
  have p : ∀ x, 0≤ψ x := fun x => (m (mem_range_self x)).1
  exact ⟨ψ,⟨k,j⟩,fun _ r => w r,p,integral_pos_of_integrable_nonneg_nonzero k.continuous
    (k.continuous.integrable_of_hasCompactSupport j) p (e.trans_ne one_ne_zero)⟩

theorem PlateFunction.blurSupport (i : PlateFunction u) (a : 0<h) (f : fitsScale ψ h) :
    fitsScale (blur u ψ) (1+2*h) := by
  let D : Set Point := {z | |z.1|+2*|z.2|≤2+2*h}
  have j : IsClosed D := isClosed_le (by fun_prop) continuous_const
  have m : Function.support (blur u ψ)⊆D := by
    intro z r
    obtain ⟨x,b,y,d,rfl⟩ := Set.mem_add.mp
      (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) (f:=u) (g:=ψ) (μ:=volume) r)
    have e : |x.1|+2*|x.2|≤2 := i.bound x ((i.pos x).lt_of_ne (Ne.symm b))
    have n := f y (subset_tsupport ψ d)
    change |x.1+y.1|+2*|x.2+y.2|≤2+2*h
    linarith only [n,e,abs_add_le x.1 y.1,abs_add_le x.2 y.2]
  intro x b
  have e : |x.1|+2*|x.2|≤2+2*h := closure_minimal m j b
  linarith

theorem RimConvergence.pressureApprox (l : RimConvergence R φ c) (a : 0<h) :
    pressure*optimum≤(1+2*h)^2*10 := by
  obtain ⟨ψ,k,f,p,q⟩ := tinyKernel a
  have b := (l.cap.blurField k).lowerBound (by positivity) (l.cap.blurSupport a f)
  rw [l.cap.blurMass k,l.envelopeExact.1,←mul_assoc] at b
  apply le_of_mul_le_mul_right _ q
  apply b.trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l.blurEnergy k p)
    (show (0:ℝ)≤5 by norm_num)) (sq_nonneg _)).trans_eq (by ring)

theorem pressureUpper : pressure*optimum≤10 := by
  obtain ⟨R,φ,c,l⟩ := extremalExists
  have k : Continuous (fun h : ℝ => (1+2*h)^2*10) := by fun_prop
  have r := ge_of_tendsto (k.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono (fun _ i => l.pressureApprox i))
  simpa using r

theorem pressureComparison : pressure ≤ capValue :=
  ((le_div_iff₀ optimum_pos).mpr pressureUpper).trans Example.capValueLower

#print axioms tinyKernel
#print axioms PlateFunction.blurSupport
#print axioms RimConvergence.pressureApprox
#print axioms pressureUpper
#print axioms pressureComparison
end Rhombus
