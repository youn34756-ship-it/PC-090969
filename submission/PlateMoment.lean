import SlabArea

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

theorem plateMoment {E : Set Point} (j : E ⊆ plate) (m : MeasurableSet E)
    (a b : ℝ) (o : Point) :
    (|a|+|b|)*volume.real E^2 ≤ 64*∫ z in E, |pairing a b o z| := by
  let S := volume.real E
  have s : 0≤S := measureReal_nonneg
  by_cases k : 0 < |a|+|b|
  · let r := S/16
    let t := (|a|+|b|)*r/2
    let W := E ∩ {z | |pairing a b o z|≤t}
    have w : W ⊆ E := inter_subset_left
    have h := slabArea (o:=o) k (show 0≤r by unfold r;positivity) (w.trans j) (fun _ g => g.2)
    have d : MeasurableSet W := m.inter (measurableSet_le (pairCont a b o).abs.measurable
      measurable_const)
    have l : E \ W ⊆ E := sdiff_subset
    have q : S/2 ≤ volume.real (E \ W) := by
      rw [measureReal_sdiff w d (plateFinite j)]
      change S/2 ≤ S-volume.real W
      unfold r at h
      linarith
    have i := pairInt a b o j
    have u := setIntegral_ge_of_const_le (m.diff d) (plateFinite (l.trans j))
      (c:=t) (fun z hz => (not_le.mp fun e => hz.2 ⟨hz.1,e⟩).le) (i.mono_set l)
    have v := setIntegral_mono_set i (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall l)
    rw [smul_eq_mul] at u
    have z := (mul_le_mul_of_nonneg_right q (by unfold t r;positivity : 0≤t)).trans (u.trans v)
    unfold t r S at z
    linarith
  have e : |a|+|b|=0 := le_antisymm (not_lt.mp k) (by positivity)
  rw [e,zero_mul]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)

#print axioms plateMoment
end Rhombus
