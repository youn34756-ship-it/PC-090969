import SliceBounds

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {f W : ℝ → ℝ} {w d p H B : ℝ}


theorem weakIntervalMono {u v : ℝ → ℝ} (j : a≤b)
    (k : IntervalIntegrable v volume a b) (m : ∀ θ∈Icc a b, 0≤u θ ∧ u θ≤v θ) :
    (∫ θ in a..b, u θ)≤∫ θ in a..b, v θ := by
  by_cases h : IntervalIntegrable u volume a b
  · exact intervalIntegral.integral_mono_on j h k (fun θ i => (m θ i).2)
  rw [intervalIntegral.integral_undef h]
  exact intervalIntegral.integral_nonneg j (fun θ i => (m θ i).1.trans (m θ i).2)

theorem cosChange (i : 0≤a) (j : a≤b) (k : b≤π/2) (h : 0≤B) (H : ℝ) (f : ℝ → ℝ) :
    (∫ x in (H+B*cos b)..(H+B*cos a), f x)=
    ∫ θ in a..b, f (H+B*cos θ)*(B*sin θ) := by
  let g := fun θ => H+B*cos θ
  let v := fun θ => B*(-sin θ)
  have e (θ) : HasDerivAt g (v θ) θ := ((hasDerivAt_cos θ).const_mul B).const_add H
  have q : ∀ θ∈Ioo (min a b) (max a b), v θ≤0 := by
    rw [min_eq_left j,max_eq_right j]
    intro θ r
    exact mul_nonpos_of_nonneg_of_nonpos h
      (neg_nonpos.mpr (trigPos (θ:=θ) ⟨i.trans r.1.le,r.2.le.trans k⟩).1)
  have a₁ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g:=f) (fun θ _ => (e θ).continuousAt.continuousWithinAt) (fun θ _ => e θ) q
  simp only [Function.comp_apply,g,v,mul_neg,intervalIntegral.integral_neg] at a₁
  rw [intervalIntegral.integral_symm,←a₁,neg_neg]

theorem Slices.arc (j : Slices f W w d p)
    (u : 0≤a) (v : a≤b) (k : b≤π/2) (x : 0≤H) (y : 0≤B) (z : H+B≤w) :
    (∫ q in (H+B*cos b)..(H+B*cos a), f q) ≤ B*(∫ θ in a..b, W θ)
      - 4*B*H*(∫ θ in a..b, cos θ) - 4*B^2*(∫ θ in a..b, cos θ^2) := by
  have A : IntervalIntegrable W volume a b := j.win.mono_set (by
    rw [uIcc_of_le v,uIcc_of_le (by positivity : 0≤π/2)];exact Icc_subset_Icc u k)
  have C := continuous_cos.intervalIntegrable a b (μ:=volume)
  have D : IntervalIntegrable (fun x => cos x^2) volume a b := (continuous_cos.pow 2).intervalIntegrable a b (μ:=volume)
  rw [cosChange u v k y,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul (4*B*H),←intervalIntegral.integral_const_mul (4*B^2),
    ←intervalIntegral.integral_sub (A.const_mul B) (C.const_mul _),
    ←intervalIntegral.integral_sub ((A.const_mul B).sub (C.const_mul _)) (D.const_mul _)]
  apply weakIntervalMono v (((A.const_mul B).sub (C.const_mul _)).sub (D.const_mul _))
  intro θ e
  have m : θ∈quadrant := ⟨u.trans e.1,e.2.trans k⟩
  have r : H+B*cos θ∈Icc 0 w :=
    ⟨add_nonneg x (mul_nonneg y (trigPos m).2),
      (add_le_add_right (mul_le_of_le_one_right y (cos_le_one θ)) H).trans z⟩
  exact ⟨mul_nonneg (j.pos _) (mul_nonneg y (trigPos m).1),by
    linarith only [mul_le_mul_of_nonneg_left (j.angle _ r _ m) y]⟩

#print axioms weakIntervalMono
#print axioms cosChange
#print axioms Slices.arc
end Rhombus
