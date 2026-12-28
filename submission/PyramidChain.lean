import PyramidMass

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


def reflectX (z : Point) : Point := (-z.1,z.2)
def reflectY (z : Point) : Point := (z.1,-z.2)

theorem mirrorChain {a b : Point} {D : ℝ} (h : Chain basePoly pyramid a b D)
    (f : Point → Point) (r : ∀ z, roof (f z)=roof z)
    (p : ∀ a b z, side (f b) (f a) z=side a b (f z))
    (w : ∀ a b t, work (f b) (f a) t=work a b t) :
    Chain basePoly pyramid (f b) (f a) D := by
  have s (z) (j : z∈basePoly) : f z∈basePoly := (r z).le.trans j
  induction h with
  | @edge a b t i j v d k =>
    rw [←w a b t]
    refine Chain.edge (s _ j) (s _ i) v (fun z u => (p a b z).le.trans (d _ (s _ u))) ?_
    intro z e
    have x : pyramid (f z)=pyramid z := by simp [pyramid,r]
    rw [p,←x]
    exact k _ (x.symm ▸ e)
  | join _ _ x y =>
    rw [add_comm]
    exact y.join x

theorem flipX {a b : Point} {D : ℝ} (h : Chain basePoly pyramid a b D) :
    Chain basePoly pyramid (reflectX b) (reflectX a) D := by
  apply mirrorChain h _ (fun z => by simp [reflectX,roof])
  · intro a b z;simp only [side,pairing,reflectX];ring
  intro a b t;simp only [work,reflectX];ring

theorem flipY {a b : Point} {D : ℝ} (h : Chain basePoly pyramid a b D) :
    Chain basePoly pyramid (reflectY b) (reflectY a) D := by
  apply mirrorChain h _ (fun z => by simp [reflectY,roof])
  · intro a b z;simp only [side,pairing,reflectY];ring
  intro a b t;simp only [work,reflectY];ring

theorem pyramidEdge {a b : Point} {D t : ℝ} (i : a∈basePoly) (j : b∈basePoly)
    (p : 0<t) (e : work a b t=D) (q : ∀ z, side a b z≤t*(roof z-1)) :
    Chain basePoly pyramid a b D := by
  rw [←e]
  apply Chain.edge i j p
  · exact fun z h => (q z).trans (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr h))
  intro z h
  rw [pyramid,max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]
  linarith only [q z]

#print axioms mirrorChain
#print axioms flipX
#print axioms flipY
#print axioms pyramidEdge
end Rhombus
