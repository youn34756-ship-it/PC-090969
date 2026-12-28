import PlateMoment

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def coordMoment (E : Set Point) (o : Point) : Point :=
  (∫ z in E, z.1-o.1, ∫ z in E, z.2-o.2)

variable {E : Set Point} {a b c : ℝ} {o : Point}

theorem pairAverage (j : E ⊆ plate) (o : Point) (a b : ℝ) :
    IntegrableOn (pairing a b o) E ∧
    (∫ z in E, pairing a b o z) = a*(coordMoment E o).1 + b*(coordMoment E o).2 := by
  have l := ((show Continuous (fun z : Point => z.1-o.1) by fun_prop).continuousOn.integrableOn_compact (μ:=volume)
    boxCompact).mono_set (j.trans plateBox)
  have r := ((show Continuous (fun z : Point => z.2-o.2) by fun_prop).continuousOn.integrableOn_compact (μ:=volume)
    boxCompact).mono_set (j.trans plateBox)
  refine ⟨(l.const_mul a).add (r.const_mul b),?_⟩
  unfold pairing coordMoment
  rw [integral_add (l.const_mul a) (r.const_mul b),integral_const_mul,integral_const_mul]

theorem cuttingPlane (j : E ⊆ plate) (m : MeasurableSet E) (q : 0≤c)
    (l : ∀ z ∈ E, pairing a b o z≤c) :
    (|a|+|b|)*volume.real E^2 ≤
      64*(volume.real E*(2*c)-(a*(coordMoment E o).1+b*(coordMoment E o).2)) := by
  obtain ⟨r,t⟩ := pairAverage j o a b
  have k := integrableOn_const (C:=2*c) (plateFinite j)
  apply (plateMoment j m a b o).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤64)
  have h : (∫ z in E, |pairing a b o z|) ≤ ∫ z in E, 2*c-pairing a b o z := by
    apply setIntegral_mono_on (pairInt a b o j) (k.sub r) m
    intro z p
    change |pairing a b o z|≤2*c-pairing a b o z
    rw [abs_le]
    constructor <;> linarith [l z p]
  rwa [integral_sub k r,setIntegral_const,smul_eq_mul,t] at h

#print axioms pairAverage
#print axioms cuttingPlane
end Rhombus
