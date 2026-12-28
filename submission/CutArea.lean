import CutSupport

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u w : Point → ℝ}

theorem inAffected {z : Point} (a : z ∈ affected u w) : 0<u z ∧ w z<u z := max_lt_iff.mp a

theorem affectedPlate (k : ∀ z, 0<u z → z ∈ plate) (w : Point → ℝ) :
    affected u w ⊆ plate := fun z p => k z (inAffected p).1

theorem affectedMeas (c : Continuous u) (a : Continuous w) : MeasurableSet (affected u w) :=
  measurableSet_lt (continuous_const.max a).measurable c.measurable

theorem chordCont (x h : ℝ) (X Y g : ℝ → ℝ) (o : Point) :
    Continuous (chordPlane x h X Y g o) := (pairCont _ _ _).neg

theorem SupportedArc.area (r : SupportedArc x h d X Y g o u)
    (c : Continuous u) (k : ∀ z, 0<u z → z ∈ plate) :
    volume.real (affected u (chordPlane x h X Y g o)) ≤ 256*(d*h) := by
  let w := chordPlane x h X Y g o
  let E := affected u w
  let q := devSize x h X Y g
  let S := volume.real E
  have a : 0<d*h := mul_pos r.speed r.pos
  have b : 0≤S := measureReal_nonneg
  change S ≤ _
  by_cases p : 0<S
  · have t := r.offsetMean o r.speed.le (r.offsetInt o r.speed.le)
    have s : 0<q := by
      have j : E.Nonempty := by
        by_contra! z
        simp [S,z] at p
      obtain ⟨z,m⟩ := j
      have h := inAffected m
      have y := (mul_pos r.bp (sub_pos.mpr h.2)).trans_le ((r.lossPoint h.1).trans t)
      exact pos_of_mul_pos_right y (by positivity)
    have j : q*S^2 ≤ 128*arcMean (offset x d X Y o) x h*S := by
      apply r.centered.area (o:=o) (affectedPlate k w) (affectedMeas c (chordCont _ _ _ _ _ _))
        (r.offsetInt o r.speed.le)
      filter_upwards [r.slacks,r.gp] with t v l
      refine ⟨v.1,?_⟩
      intro z i
      have u := inAffected i
      exact le_trans (le_add_of_nonneg_left
        (mul_pos (inv_pos.mpr l) (sub_pos.mpr u.2)).le) (v.2 z u.1)
    apply le_of_mul_le_mul_left _ (mul_pos s p)
    have m := mul_le_mul_of_nonneg_right t b
    change arcMean (offset x d X Y o) x h*S ≤ 2*(d*h)*q*S at m
    linarith only [j,m]
  exact (not_lt.mp p).trans (by positivity)

#print axioms inAffected
#print axioms affectedPlate
#print axioms affectedMeas
#print axioms chordCont
#print axioms SupportedArc.area
end Rhombus
