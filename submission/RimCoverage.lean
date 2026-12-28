import RadialDerivative

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def body (c : Curve) : Set Point :=
  {z | ∀ t∈Twice, pairing (c.X t) (c.Y t) (c.z t) z≤0}

theorem RimConvergence.nonflat (l : RimConvergence R φ c) (i : s∈Twice)
    (p : ∀ r∈Twice, contact c s r) : False := by
  let f := fun r => pairing (-c.Y s) (c.X s) (c.z s) (c.z r)
  have d (r) : HasDerivAt f _ r := l.pairDerivative (-c.Y s) (c.X s) (c.z s) r
  have j : Repeats f := fun r m => by unfold f;rw [l.closed m]
  obtain ⟨t,m,h⟩ := interiorMaximum (fun t _ => (d t).continuousAt.continuousWithinAt) j
  have v := h.hasDerivAt_eq_zero (d t)
  obtain ⟨x,y⟩ := l.sameNormal i m (p t m)
  rw [←x,←y] at v
  apply l.speedGood.ne'
  linear_combination v - c.d*(l.unit s i)

theorem RimConvergence.covers (l : RimConvergence R φ c) {z : Point}
    (m : z∈body c) (i : s∈Twice) (h : pairing (c.X s) (c.Y s) (c.z s) z=0) :
    ∃ t∈Twice, c.z t=z := by
  by_contra! k
  let x := fun r => pairing (c.X s) (c.Y s) z (c.z r)
  let y := fun r => pairing (-c.Y s) (c.X s) z (c.z r)
  have u : Repeats x := fun r p => by unfold x;rw [l.closed p]
  have v : Repeats y := fun r p => by unfold y;rw [l.closed p]
  have a (r) : x r=pairing (c.X s) (c.Y s) (c.z s) (c.z r) := by
    unfold x pairing
    unfold pairing at h
    linarith
  have b : x s=0 := by rw [a];simp [pairing]
  have d (t) (j : t∈Twice) : 0<x t^2+y t^2 := by
    have w : 0<((c.z t).1-z.1)^2+((c.z t).2-z.2)^2 := by
      by_contra! e
      apply k t j
      apply Prod.ext <;> nlinarith [sq_nonneg ((c.z t).1-z.1),sq_nonneg ((c.z t).2-z.2)]
    unfold x y pairing
    convert w using 1
    linear_combination (((c.z t).1-z.1)^2+((c.z t).2-z.2)^2)*(l.unit _ i)
  apply l.nonflat i
  have f : ∀ r∈Twice, x r=0 := by
    refine radialConstant d u v ?_ i b
    intro t j
    refine ⟨_,_,l.pairDerivative (c.X s) (c.Y s) z t,
      l.pairDerivative (-c.Y s) (c.X s) z t,(a t).le.trans (l.normals i j),?_⟩
    have p := mul_nonneg l.speedGood.le (neg_nonneg.mpr (m t j))
    unfold x y pairing
    unfold pairing at p
    convert p using 1
    linear_combination (-c.d * (c.X t*(z.1-(c.z t).1)+c.Y t*(z.2-(c.z t).2)))*(l.unit _ i)
  exact fun t j => (a t).symm.trans (f t j)

#print axioms RimConvergence.nonflat
#print axioms RimConvergence.covers
end Rhombus
