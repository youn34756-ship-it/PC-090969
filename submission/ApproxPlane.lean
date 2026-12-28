import LimitArc

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u : Point → ℝ}

theorem ArcFrame.uniformSize (k : ArcFrame x h X Y g) {B : ℝ} (a : arcMean g x h≤B) :
    devSize x h X Y g ≤ 2*(B*arcMean (reciprocal g) x h) := by
  have p := mul_le_mul_of_nonneg_right a k.bp.le
  have t := k.amgm.trans p
  have q := k.absorbSize
  unfold defect at q
  nlinarith only [p,t,q,sq_nonneg (arcMean X x h),sq_nonneg (arcMean Y x h),
    sq_nonneg (B*arcMean (reciprocal g) x h-1)]

theorem SupportedArc.planeError (r : SupportedArc x h d X Y g o u) {B : ℝ}
    (k : arcMean g x h≤B) {z : Point} (p : 0<u z) :
    u z-chordPlane x h X Y g o z ≤ 4*(d*h)*B := by
  apply le_of_mul_le_mul_left _ r.bp
  have j := r.speed
  have i := r.pos
  exact ((r.lossPoint p).trans (r.offsetMean o j.le (r.offsetInt o j.le))).trans
    ((mul_le_mul_of_nonneg_left (r.uniformSize k) (by positivity)).trans (le_of_eq (by ring)))

theorem SupportedArc.chordPrice (r : SupportedArc x h d X Y g o u) :
    work o (endPoint x h d X Y o) (scale x h d g) ≤ d*swept x g (x+h) := by
  rw [r.chordWork,div_le_iff₀ r.bp,show swept x g (x+h) = h*arcMean g x h from arcIntegral r.pos _ _]
  have k := mul_nonneg (mul_pos r.speed r.pos).le r.defectPos
  unfold defect at k
  linarith

def lowerBy (u : Point → ℝ) (ε : ℝ) (z : Point) := max 0 (u z-ε)

theorem SupportedArc.inscribed {S : Set Point} (r : SupportedArc x h d X Y g o u)
    (a : o∈S) (b : endPoint x h d X Y o∈S)
    (j : ∀ z∈S, side o (endPoint x h d X Y o) z ≤ 0)
    {B ε : ℝ} (k : arcMean g x h≤B) (e : 4*(d*h)*B≤ε) :
    ∃ D, D≤d*swept x g (x+h) ∧ Chain S (lowerBy u ε) o (endPoint x h d X Y o) D := by
  have w : 0<scale x h d g := mul_pos (mul_pos r.speed r.pos) r.bp
  refine ⟨_,r.chordPrice,Chain.edge a b w j ?_⟩
  intro z i
  have p := (lt_max_iff.mp i).resolve_left (lt_irrefl _)
  have f := r.ap.trans_le k
  have l := r.pos
  have t := r.speed
  have m := (r.planeError k (z:=z) (by linarith [show 0<4*(d*h)*B by positivity])).trans e
  rw [r.chordEquation,lowerBy,max_eq_right p.le]
  linarith [mul_le_mul_of_nonneg_left (show u z-ε ≤ chordPlane x h X Y g o z by linarith) w.le]

#print axioms ArcFrame.uniformSize
#print axioms SupportedArc.planeError
#print axioms SupportedArc.chordPrice
#print axioms SupportedArc.inscribed
end Rhombus
