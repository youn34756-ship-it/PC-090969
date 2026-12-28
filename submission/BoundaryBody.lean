import ConvexBody

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.gradNe (l : RimConvergence R φ c) (i : t∈Twice) : c.grad t≠0 := by
  intro h
  have q := DFunLike.congr_fun h (c.X t,c.Y t)
  change -c.g t * (c.X t*c.X t+c.Y t*c.Y t)=0 at q
  rw [←sq,←sq,l.unit _ i,mul_one,neg_eq_zero] at q
  exact (c.gpos _).ne' q

theorem RimConvergence.interiorEq (l : RimConvergence R φ c) :
    interior (body c) = {z | 0<envelope c c.g z} := by
  apply Subset.antisymm
  · intro z h
    have u := interior_subset h
    change 0<envelope c c.g z
    by_contra! v
    obtain ⟨r,j,rfl⟩ := l.zeroRim u (le_antisymm v (envPos _ _ _))
    have k := oneTurn (Ico_subset_Icc_self j)
    have w : IsMaxOn (fun y => -support c r y) (body c) (c.z r) := by
      intro y m
      change -support c r y ≤ -support c r (c.z r)
      apply neg_le_neg
      simp only [support,pairing,sub_self,mul_zero,add_zero]
      exact (envPos c c.g y).trans (bodyBound m c.gpos k)
    have p := (w.isLocalMax (mem_interior_iff_mem_nhds.mp h)).hasFDerivAt_eq_zero
      (supportGrad c r (c.z r)).neg
    exact l.gradNe k (neg_eq_zero.mp p)
  exact interior_maximal (fun _ h t j => (l.positiveIff.mp h t j).le)
    (isOpen_lt continuous_const l.cap.cont)

theorem RimConvergence.rimEq (l : RimConvergence R φ c) :
    frontier (body c)=c.z '' Ico 0 (1/2) := by
  rw [frontier,(bodyClosed c).closure_eq,l.interiorEq]
  ext z
  constructor
  · rintro ⟨i,j⟩
    exact l.zeroRim i (le_antisymm (not_lt.mp j) (envPos _ _ _))
  rintro ⟨t,i,rfl⟩
  have j := oneTurn (Ico_subset_Icc_self i)
  exact ⟨fun _ k => l.normals k j,not_lt.mpr (envZero _ _ j).le⟩

theorem RimConvergence.bijectiveRim (l : RimConvergence R φ c) :
    BijOn c.z (Ico 0 (1/2)) (frontier (body c)) := by
  rw [l.rimEq]
  exact ⟨mapsTo_image _ _,l.oneCircuit,fun _ j => j⟩

#print axioms RimConvergence.gradNe
#print axioms RimConvergence.interiorEq
#print axioms RimConvergence.rimEq
#print axioms RimConvergence.bijectiveRim
end Rhombus
