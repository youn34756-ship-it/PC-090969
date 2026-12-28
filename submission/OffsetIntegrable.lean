import SweptBound

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ}

theorem sweepCont (p : 0<h) (i : IntegrableOn X (arc x h)) :
    ContinuousOn (swept x X) (arc x h) := by
  have l : x≤x+h := by linarith
  have a := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr i)
    (left_mem_uIcc (a:=x) (b:=x+h))
  rw [uIcc_of_le l] at a
  apply (a.mono Ioc_subset_Icc_self).congr
  intro t j
  exact (intervalIntegral.integral_of_le j.1.le).symm

theorem ArcFrame.offsetInt (r : ArcFrame x h X Y g) (o : Point) (u : 0≤d) :
    IntegrableOn (offset x d X Y o) (arc x h) := by
  have a : ContinuousOn (fun t => (traced x d X Y o t).1-o.1) (arc x h) :=
    (continuousOn_const.sub (continuousOn_const.mul (sweepCont r.pos r.yi))).sub continuousOn_const
  have b : ContinuousOn (fun t => (traced x d X Y o t).2-o.2) (arc x h) :=
    (continuousOn_const.add (continuousOn_const.mul (sweepCont r.pos r.xi))).sub continuousOn_const
  have v := ((r.centered.sizeInt.const_mul h).add
    (r.relMean.1.mul_const (h*devSize x h X Y g))).const_mul d
  apply v.mono'
  · exact (r.xi.aestronglyMeasurable.mul (a.aestronglyMeasurable measurableSet_Ioc)).add
      (r.yi.aestronglyMeasurable.mul (b.aestronglyMeasurable measurableSet_Ioc))
  filter_upwards [r.gp,ae_restrict_mem (show MeasurableSet (arc x h) from measurableSet_Ioc)]
    with t p j
  rw [Real.norm_eq_abs]
  exact r.sweep o u j p

#print axioms sweepCont
#print axioms ArcFrame.offsetInt
end Rhombus
