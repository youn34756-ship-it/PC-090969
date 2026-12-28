import OffsetIntegrable

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def chordPlane (x h : ℝ) (X Y g : ℝ → ℝ) (o z : Point) :=
  -pairing (tilt x h X g) (tilt x h Y g) o z

def clipped (u w : Point → ℝ) (z : Point) := min (u z) (max 0 (w z))
def affected (u w : Point → ℝ) := {z | max 0 (w z) < u z}

structure SupportedArc (x h d : ℝ) (X Y g : ℝ → ℝ) (o : Point) (u : Point → ℝ)
    : Prop extends ArcFrame x h X Y g where
  speed : 0<d
  supports : ∀ᵐ t ∂volume.restrict (arc x h), ∀ z, z=o ∨ 0<u z →
    u z ≤ -g t * pairing (X t) (Y t) (traced x d X Y o t) z
  start : u o = 0

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u : Point → ℝ}

theorem planeIdentity (x h d : ℝ) (X Y g : ℝ → ℝ) (o z : Point) (t : ℝ) :
    pairing (residual x h X g t) (residual x h Y g t) o z =
    pairing (X t) (Y t) (traced x d X Y o t) z + offset x d X Y o t +
      reciprocal g t*chordPlane x h X Y g o z := by
  unfold residual offset chordPlane pairing
  ring

theorem SupportedArc.slacks (r : SupportedArc x h d X Y g o u) :
    ∀ᵐ t ∂volume.restrict (arc x h), 0≤offset x d X Y o t ∧
    ∀ z, 0<u z → reciprocal g t*(u z-chordPlane x h X Y g o z)+
      pairing (residual x h X g t) (residual x h Y g t) o z ≤ offset x d X Y o t := by
  filter_upwards [r.supports,r.gp] with t a b
  constructor
  · have e := a o (Or.inl rfl)
    rw [r.start,neg_mul,←mul_neg] at e
    have l := nonneg_of_mul_nonneg_right e b
    unfold offset pairing
    unfold pairing at l
    linear_combination l
  intro z v
  have k := a z (Or.inr v)
  rw [planeIdentity,reciprocal]
  have e := mul_le_mul_of_nonneg_left k (inv_pos.mpr b).le
  rw [←mul_assoc, mul_neg,inv_mul_cancel₀ b.ne'] at e
  linear_combination e

theorem SupportedArc.lossPoint (r : SupportedArc x h d X Y g o u)
    {z : Point} (p : 0<u z) :
    arcMean (reciprocal g) x h*(u z-chordPlane x h X Y g o z) ≤
      arcMean (offset x d X Y o) x h := by
  apply r.centered.slack (r.offsetInt o r.speed.le) r.bi (z.1-o.1) (z.2-o.2)
  exact r.slacks.mono (fun _ a => a.2 z p)

#print axioms planeIdentity
#print axioms SupportedArc.slacks
#print axioms SupportedArc.lossPoint
end Rhombus
