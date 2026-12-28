import ExactEnvelope

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.rigid (l : RimConvergence R φ c)
    (k : Continuous g) (v : ∀ t, 0<g t) (m : ∀ t, g t≤c.g t)
    (u : ∀ z, envelope c c.g z≤envelope c g z) : EqOn g c.g Once := by
  have a := l.plateEnvelope k (fun t _ => v t)
  have b := (l.massLower.trans (integral_mono l.cap.int a.int u)).trans (l.envComparison k v)
  have e : swept 0 c.g (1/2) ≤ swept 0 g (1/2) := by
    apply le_of_mul_le_mul_left _ l.speedGood
    rw [l.envelopeExact.2]
    apply le_of_mul_le_mul_left _ optimum_pos
    rwa [mul_one]
  have j := l.gCont.continuousOn.integrableOn_compact (μ:=volume)
    (show IsCompact Once from isCompact_Icc)
  have i := k.continuousOn.integrableOn_compact (μ:=volume)
    (show IsCompact Once from isCompact_Icc)
  unfold swept at e
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at e
  have w : 0 ≤ c.g-g := fun x => sub_nonneg.mpr (m x)
  have d : (∫ x in Once, (c.g-g) x)=0 := by
    apply le_antisymm _ (integral_nonneg w)
    rw [integral_sub' j i]
    exact sub_nonpos.mpr e
  have h := (integral_eq_zero_iff_of_nonneg w (j.sub i)).mp d
  have x := Measure.eqOn_of_ae_eq h (l.gCont.sub k).continuousOn continuousOn_const
    (by unfold Once; rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ)≠1/2)])
  exact fun _ y => (sub_eq_zero.mp (x y)).symm

theorem RimConvergence.periodG (l : RimConvergence R φ c) : Repeats c.g :=
  fun t ht => congrArg Real.exp (l.lr.2.2 t ht)

theorem RimConvergence.periodPair (l : RimConvergence R φ c) (z : Point) :
    Repeats (fun t => pairing (c.X t) (c.Y t) (c.z t) z) := by
  intro t m
  simp only [l.rx.2.2 t m,l.ry.2.2 t m,l.closed m]

#print axioms RimConvergence.rigid
#print axioms RimConvergence.periodG
#print axioms RimConvergence.periodPair
end Rhombus
