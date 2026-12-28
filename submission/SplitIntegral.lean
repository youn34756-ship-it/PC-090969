import AngleChange

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {f W : ℝ → ℝ} {w d p H B : ℝ}


theorem Slices.gap (j : Slices f W w d p) (a₀ : 0≤a) (u : 0≤H) (b₀ : H+a≤w) :
    (∫ q in a..(H+a), f q) ≤ 2*√5*d*H-H^2-2*H*a := by
  have i := continuous_id.intervalIntegrable a (H+a) (μ:=volume)
  have s := intervalIntegral.integral_mono_on (show a≤H+a by linarith)
    (j.int _ _) ((intervalIntegrable_const (c:=2*√5*d)).sub (i.const_mul 2))
    (fun q e => show f q≤2*√5*d-2*q from le_sub_iff_add_le.mpr (j.wall q
      ⟨a₀.trans e.1,e.2.trans b₀⟩))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (i.const_mul 2),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at s
  simp only [id_eq,integral_id] at s
  linarith only [s]

theorem splitAngle : ∃ θ∈quadrant, 4*sin θ+2*cos θ=2*√5 := by
  have a : (1/√5)^2+(2/√5)^2=1 := by rw [div_pow,div_pow,sqrtFive];norm_num
  obtain ⟨i,e,h⟩ := turnAngle a
  refine ⟨_,i,?_⟩
  rw [e,h,abs_of_pos (by positivity : (0:ℝ)<2/√5),abs_of_pos (by positivity : (0:ℝ)<1/√5)]
  field_simp
  nlinarith [sqrtFive]

theorem Slices.twoArcs (j : Slices f W w d p) (i : 0≤H) (k : 0≤B) (e : H+B=w)
    (r : a∈quadrant) :
    (∫ q in (0:ℝ)..(B*cos a), f q)+(∫ q in (H+B*cos a)..w, f q)
    ≤ B*p-4*B*H*sin a-π*B^2 := by
  have v := j.arc r.1 r.2 le_rfl le_rfl k (show 0+B≤w by linarith)
  have u := j.arc le_rfl r.1 r.2 i k e.le
  have x : IntervalIntegrable W volume 0 a := j.win.mono_set (by
    rw [uIcc_of_le r.1,uIcc_of_le (by positivity : 0≤π/2)]
    exact Icc_subset_Icc le_rfl r.2)
  have y : IntervalIntegrable W volume a (π/2) := j.win.mono_set (by
    rw [uIcc_of_le r.2,uIcc_of_le (by positivity : 0≤π/2)]
    exact Icc_subset_Icc r.1 le_rfl)
  have b := intervalIntegral.integral_add_adjacent_intervals x y
  rw [j.mean] at b
  simp only [integral_cos,integral_cos_sq,cos_pi_div_two,cos_zero,sin_zero,sin_pi_div_two,
    zero_add,zero_mul,mul_zero,mul_one,e] at u v
  linarith only [u,v,congrArg (fun x => B*x) b]

theorem Slices.comparison (j : Slices f W w d p) (i : 0≤H) (k : 0≤B) (e : H+B=w) :
    (∫ q in (0:ℝ)..w, f q) ≤ B*p+2*√5*d*H-(π*B^2+2*√5*B*H+H^2) := by
  obtain ⟨θ,t,r⟩ := splitAngle
  have v := j.twoArcs i k e t
  have y := j.gap (mul_nonneg k (trigPos t).2) i
    ((add_le_add_right (mul_le_of_le_one_right k (cos_le_one θ)) H).trans_eq e)
  rw [←intervalIntegral.integral_add_adjacent_intervals (j.int 0 (H+B*cos θ)) (j.int _ w),
    ←intervalIntegral.integral_add_adjacent_intervals (j.int 0 (B*cos θ)) (j.int _ (H+B*cos θ))]
  linarith only [v,y,congrArg (fun a => B*H*a) r]

#print axioms Slices.gap
#print axioms splitAngle
#print axioms Slices.twoArcs
#print axioms Slices.comparison
end Rhombus
