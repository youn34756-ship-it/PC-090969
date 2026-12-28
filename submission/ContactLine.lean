import SupportDirection

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.sameNormal (l : RimConvergence R φ c) (i : s∈Twice)
    (j : t∈Twice) (h : contact c s t) : c.X s=c.X t ∧ c.Y s=c.Y t := by
  obtain ⟨z,p⟩ := l.interiorPoint
  have u := envStrict p (fun t _ => c.gpos t)
  apply unitDirection (l.unit _ i) (l.unit _ j) (l.perpendicular i j h) _ (u _ j)
  have a := u _ i
  unfold contact pairing at h
  unfold pairing at a
  linarith

theorem RimConvergence.line (l : RimConvergence R φ c) (i : s∈Twice)
    (j : t∈Twice) (h : contact c s t) : commonLine c s t := by
  obtain ⟨x,y⟩ := l.sameNormal i j h
  intro z
  rw [←x,←y]
  unfold contact pairing at h
  unfold pairing
  linarith

theorem commonLine.refl (c : Curve) (s : ℝ) : commonLine c s s := fun _ => rfl

theorem commonLine.symm (p : commonLine c s t) : commonLine c t s := fun z => (p z).symm

theorem commonLine.trans {r : ℝ} (p : commonLine c s t) (q : commonLine c t r) :
    commonLine c s r := fun z => (p z).trans (q z)

theorem commonLine.contactAt (p : commonLine c s t) : contact c s t := by
  unfold contact
  rw [p]
  simp [pairing]

theorem RimConvergence.flatEq (l : RimConvergence R φ c)
    (i : s∈Once) (j : t∈Once) (q : s≤t)
    (p : commonLine c s t) (w : ∀ r∈Ioo s t, commonLine c s r) :
    c.g s=c.g t := by
  rcases q.eq_or_lt with rfl|q
  · rfl
  exact le_antisymm (l.flatBound i j q (oneTurn j) (fun r hr => p.symm.trans (w r hr))
    _ (left_mem_Icc.mpr q.le)) (l.flatBound i j q (oneTurn i) w _ (right_mem_Icc.mpr q.le))

def tangentGap (c : Curve) (s t : ℝ) := pairing (-c.Y s) (c.X s) (c.z s) (c.z t)

theorem sideGap (h : contact c s t) (z : Point) :
    side (c.z s) (c.z t) z=tangentGap c s t * pairing (c.X s) (c.Y s) (c.z s) z
      + (1-(c.X s^2+c.Y s^2))*side (c.z s) (c.z t) z := by
  unfold contact pairing at h
  unfold tangentGap side pairing
  linear_combination (c.Y s*(z.1-(c.z s).1)-c.X s*(z.2-(c.z s).2))*h

#print axioms RimConvergence.sameNormal
#print axioms RimConvergence.line
#print axioms commonLine.refl
#print axioms commonLine.symm
#print axioms commonLine.trans
#print axioms commonLine.contactAt
#print axioms RimConvergence.flatEq
#print axioms sideGap
end Rhombus
