import RimPosition

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}

theorem fullIcc {f : ℝ → ℝ} (u : Continuous f) {v : ℝ}
    (p : ∀ᵐ t ∂volume.restrict Twice, f t ≤ v) : ∀ t ∈ Twice, f t≤v := by
  have d : (fun t => min (f t) v) =ᵐ[volume.restrict Twice] f :=
    p.mono fun _ j => min_eq_left j
  have e := Measure.eqOn_of_ae_eq d (u.min continuous_const).continuousOn u.continuousOn
    (by unfold Twice;rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ)≠1)])
  exact fun _ h => min_eq_left_iff.mp (e h)

theorem RimConvergence.normals (l : RimConvergence R φ c) {s t : ℝ} (i : s∈Twice) (j : t∈Twice) :
    pairing (c.X s) (c.Y s) (c.z s) (c.z t) ≤ 0 := by
  have a := l.rx.2.1.choose_spec.continuous
  have b := l.ry.2.1.choose_spec.continuous
  have d := l.cont
  refine fullIcc (f:=fun u => pairing (c.X u) (c.Y u) (c.z u) (c.z t))
    ((a.mul (continuous_const.sub d.fst)).add (b.mul (continuous_const.sub d.snd))) ?_ s i
  filter_upwards [l.fields,ae_restrict_mem (show MeasurableSet Twice from measurableSet_Icc)] with z h m
  have e := l.position j
  have f := l.position m
  exact le_of_tendsto ((h.1.mul (e.fst_nhds.sub f.fst_nhds)).add
    (h.2.1.mul (e.snd_nhds.sub f.snd_nhds))) (Eventually.of_forall fun n =>
      (l.seq.good (φ n)).normals z t)

theorem RimConvergence.gCont (l : RimConvergence R φ c) : Continuous c.g :=
  Real.continuous_exp.comp l.lr.2.1.choose_spec.continuous

theorem RimConvergence.lower (l : RimConvergence R φ c) :
    ∀ t ∈ Twice, slopeMin≤c.g t := by
  have v : ∀ᵐ t ∂volume.restrict Twice, -c.g t ≤ -slopeMin := by
    filter_upwards [l.fields] with t h
    exact neg_le_neg (ge_of_tendsto h.2.2 (Eventually.of_forall fun n => (l.seq.good (φ n)).slope t))
  exact fun t ht => neg_le_neg_iff.mp (fullIcc l.gCont.neg v t ht)

theorem RingEnd : (1/2:ℝ) ∈ Twice := by constructor <;> norm_num

theorem oneTurn : Once ⊆ Twice := Icc_subset_Icc le_rfl RingEnd.2

theorem interiorMaximum {f : ℝ → ℝ} (u : ContinuousOn f Twice) (v : Repeats f) :
    ∃ t∈Twice, IsLocalMax f t := by
  obtain ⟨t,i,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) u
  have a : 0<(1/2:ℝ) := by norm_num
  have b : (1/2:ℝ)<1 := by norm_num
  by_cases h : t=0 ∨ t=1
  · have q : f (1/2)=f t := by
      rcases h with e|e
      · simpa [e] using v 0 (left_mem_Icc.mpr a.le)
      simpa only [e,show (1:ℝ)/2+1/2=1 by norm_num] using (v (1/2) (right_mem_Icc.mpr a.le)).symm
    have l : IsMaxOn f Twice (1/2) := fun z hz => (j hz).trans_eq q.symm
    exact ⟨_,RingEnd,l.isLocalMax (Icc_mem_nhds a b)⟩
  push Not at h
  exact ⟨t,i,j.isLocalMax (Icc_mem_nhds (i.1.lt_of_ne (Ne.symm h.1)) (i.2.lt_of_ne h.2))⟩

#print axioms fullIcc
#print axioms RimConvergence.normals
#print axioms RimConvergence.gCont
#print axioms RimConvergence.lower
#print axioms RingEnd
#print axioms oneTurn
#print axioms interiorMaximum
end Rhombus
