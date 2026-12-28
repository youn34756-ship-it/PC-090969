import PyramidChain

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem roofBounds (z : Point) :
    z.1+2*z.2 ≤ 2*roof z ∧ 25*(z.1+z.2)≤39*roof z ∧ 5*(3*z.1+z.2)≤21*roof z := by
  obtain ⟨a,b,d⟩ := (show (|z.1|+2*|z.2|)/2≤roof z ∧
    25*(|z.1|+|z.2|)/39≤roof z ∧ 5*(3*|z.1|+|z.2|)/21≤roof z from
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩)
  refine ⟨?_,?_,?_⟩ <;> linarith [le_abs_self z.1,le_abs_self z.2]

def edgeSum : ℝ := 40/210+50/195+980/700

theorem pyramidQuarter : Chain basePoly pyramid (35/25,0) (0,1) edgeSum := by
  let a : Point := (35/25,0)
  let b : Point := (33/25,6/25)
  let c : Point := (28/25,11/25)
  let d : Point := (0,1)
  have i : a∈basePoly := baseIff.mpr (by norm_num [a])
  have j : b∈basePoly := baseIff.mpr (by norm_num [b])
  have k : c∈basePoly := baseIff.mpr (by norm_num [c])
  have m : d∈basePoly := baseIff.mpr (by norm_num [d])
  unfold edgeSum
  refine ((pyramidEdge (t:=210/625) i j (by norm_num) ?_ ?_).join
    (pyramidEdge (t:=195/625) j k (by norm_num) ?_ ?_)).join
    (pyramidEdge (t:=700/625) k m (by norm_num) ?_ ?_)
  all_goals first | solve | norm_num [work,a,b,c,d]
                   | intro z;obtain ⟨u,v,w⟩ := roofBounds z
                     simp only [side,pairing,a,b,c];linarith only [u,v,w]

theorem pyramidTest : Chain basePoly pyramid (35/25,0) (35/25,0) (4*edgeSum) := by
  have h : Chain basePoly pyramid (35/25,0) (-(35/25),0) (edgeSum+edgeSum) := by
    have d := flipX pyramidQuarter
    simp only [reflectX,neg_zero] at d
    exact pyramidQuarter.join d
  have p := flipY h
  simp only [reflectY,neg_zero] at p
  rw [show 4*edgeSum=edgeSum+edgeSum+(edgeSum+edgeSum) by ring]
  exact h.join p

theorem optimumLower : 10<63*optimum := by
  have h := pyramidTest.compare pyramidAdmissible baseInside
  rw [pyramidMass,edgeSum] at h
  linarith only [h,baseArea]

theorem RimConvergence.freeSlopeVaries (l : RimConvergence R φ c) :
    ¬freeConstancy c := l.noDistance optimumLower.le

theorem RimConvergence.notCubicLoss (l : RimConvergence R φ c) :
    ¬cubicLoss c := fun h => l.freeSlopeVaries (l.localConstancy h)

#print axioms roofBounds
#print axioms pyramidQuarter
#print axioms pyramidTest
#print axioms optimumLower
#print axioms RimConvergence.freeSlopeVaries
#print axioms RimConvergence.notCubicLoss
end Rhombus
