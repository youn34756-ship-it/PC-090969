import SquareIntegral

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

structure UnitKernel (ψ : Point → ℝ) : Prop extends SmoothField ψ where
  pos : ∀ x, 0≤ψ x
  unit : mass ψ=1

theorem chooseKernel (a : 0<h) : ∃ ψ, UnitKernel ψ ∧ fitsScale ψ h := by
  obtain ⟨u,i,f,p,n⟩ := tinyKernel a
  refine ⟨fun x => u x/mass u,⟨⟨i.diff.div_const _,
    i.compact.comp_left (g:=fun t => t/mass u) (by simp)⟩,fun x => div_nonneg (p _) n.le,?_⟩,
    fun x r => f x (tsupport_comp_subset (g:=fun t => t/mass u) (by simp) u r)⟩
  unfold mass at *
  rw [integral_div,div_self n.ne']

theorem kernelRadius (f : fitsScale ψ δ) (e : ψ z≠0) : ‖z‖≤2*δ := by
  have q := f z (subset_tsupport ψ e)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  constructor <;> linarith [abs_nonneg z.1,abs_nonneg z.2]

theorem UnitKernel.test (k : UnitKernel ψ) (i : Continuous f) (d : Continuous u)
    (p : ∀ x, ψ x≠0 → |f x-u x|≤C) :
    |(∫ x, f x*ψ x)-(∫ x, u x*ψ x)|≤C := by
  have a := k.cc.mul i
  have b := k.cc.mul d
  rw [←integral_sub a.int b.int]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (show (∫ x, C*ψ x)≤C by rw [integral_const_mul,show (∫ x, ψ x)=1 from k.unit];simp)
  apply integral_mono (a.int.sub b.int).abs (k.int.const_mul _)
  intro x
  simp only [Pi.sub_apply,←sub_mul,abs_mul,abs_of_nonneg (k.pos x)]
  by_cases r : ψ x=0
  · simp [r]
  exact mul_le_mul_of_nonneg_right (p _ r) (k.pos _)

theorem UnitKernel.lip (k : UnitKernel ψ) (i : LipschitzWith K u) :
    LipschitzWith K (blur u ψ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,blur,convolution_mul_swap,convolution_mul_swap]
  apply k.test (i.continuous.comp (continuous_const.sub continuous_id))
    (i.continuous.comp (continuous_const.sub continuous_id))
  intro z _
  simpa [Real.dist_eq] using i.dist_le_mul (x-z) (y-z)

theorem UnitKernel.close (k : UnitKernel ψ) (i : LipschitzWith K u) (f : fitsScale ψ δ)
    (x : Point) : |blur u ψ x-u x|≤K*(2*δ) := by
  have d : (∫ y, u x*ψ y)=u x := by rw [integral_const_mul,show (∫ y, ψ y)=1 from k.unit];simp
  rw [blur,convolution_mul_swap]
  conv_lhs => arg 1;rhs;rw [←d]
  apply k.test (i.continuous.comp (continuous_const.sub continuous_id)) continuous_const
  intro z e
  have r := i.dist_le_mul (x-z) x
  simp only [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg] at r
  exact r.trans (mul_le_mul_of_nonneg_left (kernelRadius f e) (by positivity))

#print axioms chooseKernel
#print axioms kernelRadius
#print axioms UnitKernel.test
#print axioms UnitKernel.lip
#print axioms UnitKernel.close
end Rhombus
