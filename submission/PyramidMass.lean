import PyramidArea

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


open scoped Pointwise

theorem pyramidSection (p : 0<t) (q : t<1) :
    {z | t≤pyramid z} = (1-t) • basePoly := by
  have k := sub_pos.mpr q
  ext z
  rw [mem_ofPred_eq,pyramid,le_max_iff,or_iff_right p.not_ge,mem_smul_set]
  constructor
  · intro h
    refine ⟨(1-t)⁻¹ • z,?_,smul_inv_smul₀ k.ne' z⟩
    change roof _≤1
    rw [roofScale (inv_nonneg.mpr k.le),inv_mul_le_iff₀ k]
    linarith
  rintro ⟨y,h,rfl⟩
  rw [roofScale k.le]
  exact le_sub_comm.mpr (mul_le_of_le_one_right k.le (show roof y≤1 from h))

theorem pyramidLayer (p : 0<t) (q : t<1) :
    volume.real {z | t≤pyramid z} = volume.real basePoly*(1-t)^2 := by
  let inst : Measure.IsAddHaarMeasure (volume : Measure Point) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  rw [pyramidSection p q,Measure.real,Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr q.le),
    Module.finrank_prod,Module.finrank_self,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    mul_comm]
  rfl

theorem pyramidMass : mass pyramid=volume.real basePoly/3 := by
  rw [mass,pyramidAdmissible.int.integral_eq_integral_meas_le
    (Eventually.of_forall pyramidAdmissible.pos)]
  let f := fun t => volume.real {z | t≤pyramid z}
  have w : (∫ t in Ioi (0:ℝ), f t) = ∫ t in Ioc (0:ℝ) 1, f t := by
    have h : ∀ t∉Iic (1:ℝ), f t=0 := by
      intro t i
      have d : 1<t := lt_of_not_ge i
      have e : {z | t≤pyramid z}=∅ := eq_empty_of_forall_notMem fun z j =>
        (show pyramid z≤1 from max_le zero_le_one (sub_le_self _ (roofPos z))).not_gt
          (d.trans_le j)
      simp [f,e]
    have m := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ:=volume.restrict (Ioi (0:ℝ))) h
    rw [Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi] at m
    exact m.symm
  refine w.trans ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have e : EqOn f (fun t => volume.real basePoly*(1-t)^2) (Ioo 0 1) :=
    fun _ i => pyramidLayer i.1 i.2
  rw [setIntegral_congr_fun measurableSet_Ioo e,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,integrateQuadratic]
  ring

#print axioms pyramidSection
#print axioms pyramidLayer
#print axioms pyramidMass
end Rhombus
