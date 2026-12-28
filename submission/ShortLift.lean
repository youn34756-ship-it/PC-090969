import BoundaryBody

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def sameNode (c : Curve) (s t : ℝ) :=
  c.z s=c.z t ∧ c.X s=c.X t ∧ c.Y s=c.Y t ∧ c.g s=c.g t

theorem sameNode.trans {r : ℝ} (a : sameNode c s t) (b : sameNode c t r) : sameNode c s r :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩

theorem RimConvergence.shiftNode (l : RimConvergence R φ c) (i : s∈Once) :
    sameNode c s (s+1/2) := ⟨(l.closed i).symm,(l.rx.2.2 _ i).symm,
      (l.ry.2.2 _ i).symm,(l.periodG _ i).symm⟩

theorem RimConvergence.shortLift (l : RimConvergence R φ c) (i : s∈Twice) (j : t∈Twice) :
    ∃ a∈Twice, ∃ b∈Twice, sameNode c s a ∧ sameNode c t b ∧ |a-b|≤1/4 := by
  have u (x) (p : x∈Twice) : ∃ r∈Once, sameNode c x r := by
    obtain ⟨r,k,h,g,z⟩ := l.reduce p
    obtain ⟨a,b⟩ := l.sameNormal p (oneTurn k) h.contactAt
    exact ⟨r,k,z,a,b,g⟩
  obtain ⟨a,m,x⟩ := u s i
  obtain ⟨b,n,y⟩ := u t j
  rcases le_or_gt |a-b| (1/4) with h|h
  · exact ⟨a,oneTurn m,b,oneTurn n,x,y,h⟩
  rcases lt_abs.mp h with h|h
  · refine ⟨a,oneTurn m,b+1/2,⟨by linarith [n.1],by linarith [n.2]⟩,
      x,y.trans (l.shiftNode n),abs_le.mpr ?_⟩
    constructor <;> linarith [m.2,n.1]
  refine ⟨a+1/2,⟨by linarith [m.1],by linarith [m.2]⟩,b,oneTurn n,
    x.trans (l.shiftNode m),y,abs_le.mpr ?_⟩
  constructor <;> linarith [m.1,n.2]

theorem RimConvergence.distinct (l : RimConvergence R φ c) (i : s∈Twice) (j : t∈Twice)
    (p : s<t) (q : t-s≤1/4) : c.z s≠c.z t := by
  intro e
  rcases le_or_gt t (1/2) with h|h
  · obtain ⟨a,b⟩ := l.simple ⟨i.1,p.le.trans h⟩ ⟨j.1,h⟩ p e
    linarith
  have m : t-1/2∈Once := ⟨by linarith,by linarith [j.2]⟩
  have d : c.z t=c.z (t-1/2) := by simpa using l.closed m
  rcases le_or_gt s (1/2) with k|k
  · obtain ⟨a,b⟩ := l.simple m ⟨i.1,k⟩ (by linarith) (d.symm.trans e.symm)
    linarith
  have n : s-1/2∈Once := ⟨by linarith,by linarith [i.2]⟩
  have f : c.z s=c.z (s-1/2) := by simpa using l.closed n
  obtain ⟨a,b⟩ := l.simple n m (by linarith) (f.symm.trans (e.trans d))
  linarith

#print axioms sameNode.trans
#print axioms RimConvergence.shiftNode
#print axioms RimConvergence.shortLift
#print axioms RimConvergence.distinct
end Rhombus
