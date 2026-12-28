import PlateImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

abbrev Point := ℝ × ℝ

def slabBox : Set Point := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2
def plate : Set Point := {p | |p.1|+2*|p.2|≤2}
def pairing (a b : ℝ) (o p : Point) := a*(p.1-o.1)+b*(p.2-o.2)

theorem plateBox : plate ⊆ slabBox := by
  intro p h
  change |p.1|+2*|p.2|≤2 at h
  exact ⟨abs_le.mp (by linarith [abs_nonneg p.2] : |p.1|≤2),
    abs_le.mp (by linarith [abs_nonneg p.1] : |p.2|≤2)⟩

theorem boxCompact : IsCompact slabBox := isCompact_Icc.prod isCompact_Icc

theorem plateFinite {E : Set Point} (h : E ⊆ plate) : volume E ≠ ⊤ :=
  (measure_mono (h.trans plateBox)).trans_lt boxCompact.measure_lt_top |>.ne

theorem stripBound {S : Set Point} {r : ℝ} (h : 0≤r)
    (T : Point → Point) (p : MeasurePreserving T)
    (u : ∀ z ∈ S, |(T z).1|≤2) (v : ∀ z ∈ S, |(T z).2|≤r) :
    volume.real S ≤ 8*r := by
  let R := Icc (-2:ℝ) 2 ×ˢ Icc (-r) r
  have m : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have e := p.measure_preimage m.nullMeasurableSet
  have j : S ⊆ T ⁻¹' R := fun z hz => ⟨abs_le.mp (u z hz),abs_le.mp (v z hz)⟩
  have l : volume (T ⁻¹' R) ≠ ⊤ := by
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  apply (measureReal_mono j l).trans
  rw [Measure.real,e]
  change ((volume.prod volume) (Icc (-2:ℝ) 2 ×ˢ Icc (-r) r)).toReal ≤ _
  rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by linarith)]
  linarith

theorem shear (a b : ℝ) (o : Point) :
    MeasurePreserving (fun z : Point => (z.1,(a*(z.1-o.1)/b-o.2)+z.2)) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (by unfold Function.uncurry;fun_prop) (Eventually.of_forall fun x =>
      (measurePreserving_add_left volume (a*(x-o.1)/b-o.2)).map_eq)

#print axioms plateBox
#print axioms boxCompact
#print axioms plateFinite
#print axioms stripBound
#print axioms shear
end Rhombus
