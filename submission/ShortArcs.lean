import RimVariance

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure SmallOscillation (F : ℕ → ℝ → ℝ) (B C δ : ℝ) (ξ : ℕ → ℝ) : Prop where
  positive : 0<C
  mass : 0≤B
  radius : 0<δ
  deficit : Tendsto ξ atTop (𝓝 0)
  ints : ∀ j, IntegrableOn (F j) Rim
  bound : ∀ j, (∫ t in Rim, |F j t|) ≤ B
  variance : ∀ j x h, 0<h → h≤δ → 0≤x → x+h≤1 →
    IntegrableOn (fluctuation (F j) x h) (arc x h) ∧
    (∫ t in arc x h, fluctuation (F j) x h t) ≤ C*(h^3+ξ j)

variable {F : ℕ → ℝ → ℝ} {B C δ : ℝ} {ξ : ℕ → ℝ}

def arcConstant (B C δ : ℝ) := (2*C+1)/2 + 2*B/δ^2

theorem SmallOscillation.control (a : SmallOscillation F B C δ ξ) :
    ArcControl F B (arcConstant B C δ) := by
  have c := a.positive
  have b := a.mass
  have d := a.radius
  refine ⟨by unfold arcConstant;positivity,a.ints,a.bound,?_⟩
  intro h p
  filter_upwards [a.deficit.eventually (gt_mem_nhds (by positivity : 0<h^3))] with j v
  intro x i k
  by_cases m : h≤δ
  · obtain ⟨r,w⟩ := a.variance j x h p m i k
    have z := arcErrorBound p ((a.ints j).mono_set (arcSub i k)) r
      (w.trans (show C*(h^3+ξ j) ≤ 2*C*h^3 by nlinarith))
    unfold arcConstant
    exact z.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  apply (arcGlobal p (a.ints j) (a.bound j) i k).trans
  have t : 2*B/δ^2*δ^2 = 2*B := div_mul_cancel₀ _ (by positivity)
  rw [←t]
  apply mul_le_mul _ _ (by positivity) (by unfold arcConstant;positivity)
  · exact le_add_of_nonneg_left (by positivity)
  · nlinarith

#print axioms SmallOscillation.control
end Rhombus
