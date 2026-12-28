import TestCap

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u : Point → ℝ}

def endPoint (x h d : ℝ) (X Y : ℝ → ℝ) (o : Point) :=
  traced x d X Y o (x+h)

def scale (x h d : ℝ) (g : ℝ → ℝ) :=
  d*h*arcMean (reciprocal g) x h

theorem endFormula (p : 0<h) (x d : ℝ) (X Y : ℝ → ℝ) (o : Point) :
    endPoint x h d X Y o =
      (o.1-d*h*arcMean Y x h,o.2+d*h*arcMean X x h) := by
  have t (f : ℝ → ℝ) : swept x f (x+h) = h*arcMean f x h := arcIntegral p _ _
  simp only [endPoint,traced,t,mul_assoc]

theorem SupportedArc.chordEquation (r : SupportedArc x h d X Y g o u) (z : Point) :
    side o (endPoint x h d X Y o) z = -scale x h d g*chordPlane x h X Y g o z := by
  have b := r.bp
  rw [endFormula r.pos]
  simp only [side,pairing,scale,chordPlane,tilt]
  field_simp
  ring

theorem SupportedArc.chordWork (r : SupportedArc x h d X Y g o u) :
    work o (endPoint x h d X Y o) (scale x h d g) =
    d*h*(arcMean X x h^2+arcMean Y x h^2)/arcMean (reciprocal g) x h := by
  have b := r.bp
  have i := r.pos
  have j := r.speed
  rw [endFormula i]
  simp only [work,scale]
  field_simp
  ring

def retained (x h d : ℝ) (X Y g : ℝ → ℝ) (o : Point) (u : Point → ℝ) :=
  ∃ S, S ⊆ plate ∧ (∀ z ∈ S, side o (endPoint x h d X Y o) z ≤ 0) ∧
    Chain S u (endPoint x h d X Y o) o (1-d*h*arcMean g x h)

theorem SupportedArc.cutWork (r : SupportedArc x h d X Y g o u)
    (f : PlateFunction u) (k : retained x h d X Y g o u) :
    mass (clipped u (chordPlane x h X Y g o)) ≤ optimum*
      (1-d*h*arcMean g x h+d*h*(arcMean X x h^2+arcMean Y x h^2)/arcMean (reciprocal g) x h) := by
  obtain ⟨S,i,j,l⟩ := k
  let w := chordPlane x h X Y g o
  have h₀ := l.less (v:=clipped u w) (fun _ => min_le_left _ _)
  have p : 0<scale x h d g := mul_pos (mul_pos r.speed r.pos) r.bp
  have q : Chain S (clipped u w) o (endPoint x h d X Y o)
      (work o (endPoint x h d X Y o) (scale x h d g)) := by
    apply Chain.edge l.endpoints.2 l.endpoints.1 p j
    intro z v
    rw [r.chordEquation]
    have e : 0<w z := (lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)
    have a : clipped u w z ≤ w z := by unfold clipped;rw [max_eq_right e.le];exact min_le_right _ _
    have t := mul_le_mul_of_nonneg_left a p.le
    unfold w at t ⊢
    linarith
  rw [←r.chordWork]
  exact (h₀.join q).compare (f.clip (chordCont _ _ _ _ _ _)) i

#print axioms endFormula
#print axioms SupportedArc.chordEquation
#print axioms SupportedArc.chordWork
#print axioms SupportedArc.cutWork
end Rhombus
