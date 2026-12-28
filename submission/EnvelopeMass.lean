import EnvelopeLimit

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}

theorem RimConvergence.massLower (l : RimConvergence R φ c) :
    optimum≤mass (envelope c c.g) := by
  let E := fun j => excess (R (φ j)) c
  have i (j) : Continuous (E j) := continuous_const.max
    ((l.seq.good (φ j)).admissible.cont.sub l.cap.cont)
  have t : Tendsto (fun j => ∫ z in slabBox, E j z) atTop (𝓝 0) := by
    have k := tendsto_integral_of_dominated_convergence (F:=E) (f:=fun _ => (0:ℝ))
      (μ:=volume.restrict slabBox) (fun _ => (2:ℝ)) (fun j => (i j).aestronglyMeasurable)
      (integrableOn_const boxCompact.measure_lt_top.ne)
      (fun j => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤E j z from le_max_left _ _)]
        apply max_le (by norm_num)
        linarith [((l.seq.good (φ j)).chain 0).height z,l.cap.pos z])
      (Eventually.of_forall l.excessLimit)
    simpa only [integral_zero] using k
  have d := t.add_const (mass (envelope c c.g))
  rw [zero_add] at d
  apply le_of_tendsto_of_tendsto (l.seq.limit.comp l.strict.tendsto_atTop) d
  refine Eventually.of_forall fun j => ?_
  have a := (l.seq.good (φ j)).admissible
  change mass (R (φ j)).u ≤ (∫ z in slabBox, E j z)+mass (envelope c c.g)
  rw [a.massEq,l.cap.massEq,←integral_add ((i j).continuousOn.integrableOn_compact boxCompact)
    l.cap.int.integrableOn]
  apply integral_mono a.int.integrableOn
    (((i j).continuousOn.integrableOn_compact boxCompact).add l.cap.int.integrableOn)
  exact fun z => sub_le_iff_le_add.mp (le_max_right _ _)

theorem RimConvergence.workUpper (l : RimConvergence R φ c) :
    c.d*swept 0 c.g (1/2) ≤ 1 := by
  let F := fun j t => min ((R (φ j)).g t) (c.g t)
  have u : Ioc (0:ℝ) (1/2) ⊆ Twice := Ioc_subset_Icc_self.trans oneTurn
  have v := l.gCont.continuousOn.integrableOn_compact (μ:=volume)
    (show IsCompact Once from isCompact_Icc)
  have w := v.mono_set Ioc_subset_Icc_self
  have f (j) := ((l.seq.good (φ j)).run 0 (1/2) (by norm_num)).gInt
  have k (j) : IntegrableOn (F j) (Ioc 0 (1/2)) := by
    apply w.mono' (((f j).aemeasurable.min w.aemeasurable).aestronglyMeasurable)
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (neg_nonpos.mpr (Real.exp_pos _).le)
      (le_min ((l.seq.good (φ j)).pos t).le (Real.exp_pos _).le),min_le_right _ _⟩
  have e : Tendsto (fun j => swept 0 (F j) (1/2)) atTop (𝓝 (swept 0 c.g (1/2))) := by
    apply tendsto_integral_of_dominated_convergence c.g (fun j => (k j).aestronglyMeasurable) w
    · intro j
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤F j t from le_min
        ((l.seq.good _).pos t).le (Real.exp_pos _).le)]
      exact min_le_right _ _
    filter_upwards [ae_mono (Measure.restrict_mono u le_rfl) l.fields] with t h
    simpa only [min_self] using h.2.2.min (tendsto_const_nhds (x:=c.g t))
  apply le_of_tendsto (l.speed.mul e)
  refine Eventually.of_forall fun j => ?_
  exact (mul_le_mul_of_nonneg_left (integral_mono (k j) (f j)
    (fun _ => min_le_left _ _)) (l.seq.good _).speed.le).trans_eq (l.seq.good _).normalize

#print axioms RimConvergence.massLower
#print axioms RimConvergence.workUpper
end Rhombus
