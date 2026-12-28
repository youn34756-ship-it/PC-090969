import ShortArcs

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {F : ℕ → ℝ → ℝ} {B C δ : ℝ} {ξ : ℕ → ℝ}
  {g : ℝ → ℝ} {φ : ℕ → ℕ}

/-- Two traversals in the parameter interval make the starting point an interior point. -/
def Repeats (f : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) (1/2), f (x+1/2) = f x

theorem RimLimit.repeats (r : RimLimit F φ g) (c : Continuous g)
    (p : ∀ j, Repeats (F j)) : Repeats g := by
  have t := r.2.2.2
  rw [show Rim=Ioc (0:ℝ) 1 from rfl,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Icc] at t
  have u := (measurePreserving_add_right volume (1/2:ℝ)).quasiMeasurePreserving.ae t
  have e : (fun x => g (x+1/2)) =ᵐ[volume.restrict (Icc (0:ℝ) (1/2))] g := by
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [t,u] with x a b
    intro i
    have v : x ∈ Icc (0:ℝ) 1 := ⟨i.1,by linarith [i.2]⟩
    have w : x+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [i.1],by linarith [i.2]⟩
    exact tendsto_nhds_unique ((b w).congr' (Eventually.of_forall fun k =>
      p (φ k) x i)) (a v)
  have d : Continuous (fun x => g (x+1/2)) := c.comp (continuous_id.add continuous_const)
  exact fun _ hx => Measure.eqOn_of_ae_eq e d.continuousOn c.continuousOn
    (by rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ)≠1/2)]) hx

theorem SmallOscillation.periodicLimit (a : SmallOscillation F B C δ ξ)
    (p : ∀ j, Repeats (F j)) :
    ∃ φ v, RimLimit F φ v ∧ LipschitzWith (8*arcConstant B C δ).toNNReal v ∧ Repeats v := by
  obtain ⟨φ,v,r,l⟩ := a.control.lipschitzLimit
  exact ⟨φ,v,r,l,r.repeats l.continuous p⟩

#print axioms RimLimit.repeats
#print axioms SmallOscillation.periodicLimit
end Rhombus
