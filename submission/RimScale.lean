import RimDiameter

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData}

theorem PolygonRim.smallMass (k : PolygonRim r) : mass r.u ≤ 2*r.d^2 := by
  have a : IsCompact (nearbyBox r) := isCompact_Icc.prod isCompact_Icc
  have e : volume.real (nearbyBox r)=r.d^2 := by
    unfold nearbyBox Measure.real
    rw [show (volume : Measure Point)=volume.prod volume from rfl,Measure.prod_prod,
      ENNReal.toReal_mul,Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [k.speed]),ENNReal.toReal_ofReal (by linarith [k.speed])]
    ring
  have j : ∀ z ∉ nearbyBox r, r.u z=0 := fun z t =>
    le_antisymm (not_lt.mp fun p => t (k.localBox p)) (k.admissible.pos z)
  have b := setIntegral_mono_on k.admissible.int.integrableOn
    (integrableOn_const (C:=(2:ℝ)) a.measure_lt_top.ne) a.measurableSet
    (fun z _ => by simpa only [mul_one] using (k.chain 0).height z)
  rw [setIntegral_const,e,smul_eq_mul,setIntegral_eq_integral_of_forall_compl_eq_zero j] at b
  exact b.trans (le_of_eq (mul_comm _ _))

theorem PolygonRim.maxHeight (k : PolygonRim r) (t : ℝ) (z : Point) :
    r.u z ≤ 8*r.g t := by
  by_cases j : 0<r.u z
  · have i := plateBox (k.inside t)
    have l := plateBox (k.admissible.bound _ j)
    have u : |z.1-(r.z t).1| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [i.1.1,i.1.2,l.1.1,l.1.2]
    have v : |z.2-(r.z t).2| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [i.2.1,i.2.2,l.2.1,l.2.2]
    have q : |pairing (r.X t) (r.Y t) (r.z t) z|≤8 := by
      unfold pairing
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      linarith [mul_le_mul (k.axes t).1 u (abs_nonneg _) zero_le_one,
        mul_le_mul (k.axes t).2 v (abs_nonneg _) zero_le_one]
    apply (k.support t z j).trans
    nlinarith [(abs_le.mp q).1,k.pos t]
  linarith [k.pos t]

theorem PolygonRim.slopeFloor (k : PolygonRim r) (t : ℝ) : mass r.u ≤ 128*r.g t := by
  have h := setIntegral_mono_on k.admissible.int.integrableOn
    (integrableOn_const (C:=8*r.g t) boxCompact.measure_lt_top.ne) boxCompact.measurableSet
    (fun z _ => k.maxHeight t z)
  rw [setIntegral_const,boxArea,←k.admissible.massEq,smul_eq_mul] at h
  linarith

#print axioms PolygonRim.smallMass
#print axioms PolygonRim.maxHeight
#print axioms PolygonRim.slopeFloor
end Rhombus
