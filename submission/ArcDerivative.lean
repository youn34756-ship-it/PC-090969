import HalfMeans

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {g : ℝ → ℝ} {x y C : ℝ}

theorem ArcRegular.atPoint (r : ArcRegular g C) (i : x ∈ Icc (0:ℝ) 1)
    (j : y ∈ Icc (0:ℝ) 1) (q : y≠x) (d : HasDerivAt (primitive g) (g x) x) :
    |g x-slope (primitive g) x y|≤4*C*|y-x| := by
  let z := fun n : ℕ => x+(1/2:ℝ)^n*(y-x)
  have u (n : ℕ) : z n ≠ x := by
    unfold z
    exact ne_of_apply_ne (fun a => a-x) (by
      rw [add_sub_cancel_left,sub_self]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr q))
  have v (n : ℕ) : z n ∈ Icc (0:ℝ) 1 := by
    have a : 0≤(1/2:ℝ)^n := by positivity
    have b := pow_le_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (n:=n)
    unfold z
    constructor <;> nlinarith [i.1,i.2,j.1,j.2,mul_nonneg (sub_nonneg.mpr b) i.1,
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr i.2)]
  have t : Tendsto z atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall u⟩
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    simpa [z] using (a.mul_const (y-x)).const_add x
  have l (n : ℕ) : |slope (primitive g) x (z n)-slope (primitive g) x y| +
      4*C*|z n-x| ≤ 4*C*|y-x| := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have e : z (n+1)=(x+z n)/2 := by unfold z;rw [pow_succ];ring
      have f : |z (n+1)-x|=|z n-x|/2 := by
        rw [e,show (x+z n)/2-x=(z n-x)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have a := r.mid i (v n) (u n)
      rw [←e] at a
      rw [f]
      linarith only [a,ih,abs_sub_le (slope (primitive g) x (z (n+1)))
        (slope (primitive g) x (z n)) (slope (primitive g) x y)]
  have a := ((hasDerivAt_iff_tendsto_slope.mp d).comp t).sub_const (slope (primitive g) x y)
  have b := (t.mono_right nhdsWithin_le_nhds).sub_const x
  have m := a.abs.add (b.abs.const_mul (4*C))
  rw [sub_self,abs_zero,mul_zero,add_zero] at m
  exact le_of_tendsto m (Eventually.of_forall l)

#print axioms ArcRegular.atPoint
end Rhombus
