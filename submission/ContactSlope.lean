import ArcOrder

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.orderedSlope (l : RimConvergence R φ c)
    (i : s∈Once) (j : t∈Once) (p : s≤t) (w : commonLine c s t) :
    c.g s=c.g t := by
  rcases p.eq_or_lt with rfl|p
  · rfl
  have h := w.contactAt
  rcases lt_or_ge 0 (tangentGap c s t) with a|a
  · apply l.flatEq i j p.le w
    intro r u
    have k : r∈Once := ⟨i.1.trans u.1.le,u.2.le.trans j.2⟩
    have d := l.ordered i k j u.1.le u.2.le
    rw [sideFlip,l.gapForm i h] at d
    exact l.line (oneTurn i) (oneTurn k) (le_antisymm (l.normals (oneTurn i) (oneTurn k))
      (nonneg_of_mul_nonneg_right (neg_nonpos.mp d) a))
  have e (r) (k : r∈Once) (q : r≤s ∨ t≤r) : commonLine c s r := by
    apply l.line (oneTurn i) (oneTurn k)
    rcases a.eq_or_lt with b|b
    · exact l.duplicateLine i j k p q (l.zeroGap i h b)
    have d := l.outsideOrder i j k p.le q
    rw [l.gapForm i h] at d
    exact le_antisymm (l.normals (oneTurn i) (oneTurn k))
      (nonneg_of_mul_nonpos_right d b)
  have z : (0:ℝ)∈Once := left_mem_Icc.mpr (by norm_num)
  have m : (1/2:ℝ)∈Once := right_mem_Icc.mpr (by norm_num)
  have f := (e 0 z (Or.inl i.1)).symm
  have x := l.flatEq z i i.1 f (fun r hr =>
    f.trans (e r ⟨hr.1.le,hr.2.le.trans i.2⟩ (Or.inl hr.2.le)))
  have y := l.flatEq j m j.2 (w.symm.trans (e _ m (Or.inr j.2))) (fun r hr =>
    w.symm.trans (e r ⟨j.1.trans hr.1.le,hr.2.le⟩ (Or.inr hr.1.le)))
  have o : c.g (1/2)=c.g 0 := by simpa using l.periodG 0 z
  exact x.symm.trans (o.symm.trans y.symm)

theorem RimConvergence.reduce (l : RimConvergence R φ c) (i : s∈Twice) :
    ∃ r∈Once, commonLine c s r ∧ c.g s=c.g r ∧ c.z s=c.z r := by
  rcases le_total s (1/2) with k|k
  · exact ⟨s,⟨i.1,k⟩,.refl _ _,rfl,rfl⟩
  have w : s-1/2∈Once := ⟨by linarith,by linarith [i.2]⟩
  refine ⟨_,w,fun z => ?_,?_,?_⟩
  · simpa using l.periodPair z _ w
  · simpa using l.periodG _ w
  simpa using l.closed w

theorem RimConvergence.contactSlope (l : RimConvergence R φ c)
    (i : s∈Twice) (j : t∈Twice) (p : contact c s t) : c.g s=c.g t := by
  obtain ⟨a,u,e,x,_⟩ := l.reduce i
  obtain ⟨b,v,f,y,_⟩ := l.reduce j
  have w := e.symm.trans ((l.line i j p).trans f)
  rw [x,y]
  rcases le_total a b with h|h
  · exact l.orderedSlope u v h w
  exact (l.orderedSlope v u h w.symm).symm

#print axioms RimConvergence.orderedSlope
#print axioms RimConvergence.reduce
#print axioms RimConvergence.contactSlope
end Rhombus
