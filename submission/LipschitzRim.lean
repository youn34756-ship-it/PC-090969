import ArcDerivative

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {F : ℕ → ℝ → ℝ} {B C : ℝ} {g : ℝ → ℝ} {φ : ℕ → ℕ}

theorem ArcRegular.representative (r : ArcRegular g C) (p : 0<C) :
    ∃ v : ℝ → ℝ, LipschitzWith (8*C).toNNReal v ∧ g =ᵐ[volume.restrict Rim] v := by
  let S := {x ∈ Icc (0:ℝ) 1 | HasDerivAt (primitive g) (g x) x}
  have a : ∀ᵐ x ∂volume.restrict Rim, x ∈ S := by
    have t := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (zero_le_one : (0:ℝ)≤1)).mpr r.ints).ae_hasDerivAt_integral
    rw [uIcc_of_le zero_le_one] at t
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
      ae_restrict_of_ae t] with x h d
    have b := Ioc_subset_Icc_self h
    exact ⟨b,d b 0 (left_mem_Icc.mpr zero_le_one)⟩
  have v : LipschitzOnWith (8*C).toNNReal g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
    by_cases e : y=x
    · simp [e]
    have b := r.atPoint hx.1 hy.1 e hx.2
    have c := r.atPoint hy.1 hx.1 (Ne.symm e) hy.2
    rw [abs_sub_comm y x] at b
    rw [slope_comm _ y x,abs_sub_comm (g y)] at c
    linarith only [b,c,abs_sub_le (g x) (slope (primitive g) x y) (g y)]
  obtain ⟨u,w,t⟩ := v.extend_real
  exact ⟨u,w,a.mono fun _ m => t m⟩

theorem RimLimit.replace (r : RimLimit F φ g) {v : ℝ → ℝ}
    (e : g =ᵐ[volume.restrict Rim] v) : RimLimit F φ v := by
  refine ⟨r.1,r.2.1.congr e,?_,?_⟩
  · apply r.2.2.1.congr'
    refine Eventually.of_forall fun i => integral_congr_ae ?_
    filter_upwards [e] with x a
    rw [a]
  filter_upwards [e,r.2.2.2] with x a b
  rwa [←a]

theorem ArcControl.lipschitzLimit (h : ArcControl F B C) :
    ∃ φ v, RimLimit F φ v ∧ LipschitzWith (8*C).toNNReal v := by
  obtain ⟨φ,g,r⟩ := h.compact
  have a : ArcRegular g C := ⟨r.2.1,fun _ _ p i j => h.transfer r p i j⟩
  obtain ⟨v,l,e⟩ := a.representative h.pos
  exact ⟨φ,v,r.replace e,l⟩

#print axioms ArcRegular.representative
#print axioms RimLimit.replace
#print axioms ArcControl.lipschitzLimit
end Rhombus
