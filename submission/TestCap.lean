import ChainOptimum

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def testSquare : Set Point := {p | |p.1|≤1/2 ∧ |p.2|≤1/2}
def testCap (p : Point) := max 0 (1/2-max |p.1| |p.2|)

theorem squarePlate : testSquare ⊆ plate := by
  intro p h
  change |p.1|+2*|p.2|≤2
  linarith [h.1,h.2]

theorem testAdmissible : PlateFunction testCap := by
  refine ⟨by unfold testCap;fun_prop,fun _ => le_max_left _ _,?_⟩
  intro z p
  unfold testCap at p
  have m := lt_max_iff.mp p
  have a := max_lt_iff.mp (sub_pos.mp (m.resolve_left (lt_irrefl _)))
  exact squarePlate ⟨a.1.le,a.2.le⟩

theorem squareEdge {a b : Point} (i : a∈testSquare) (j : b∈testSquare)
    (k : work a b 1=1)
    (e : ∀ z, side a b z+1/2 ≤ max |z.1| |z.2|) : Chain testSquare testCap a b 1 := by
  rw [←k]
  apply Chain.edge i j (by norm_num)
  · intro z h
    linarith [(e z).trans (max_le h.1 h.2)]
  intro z p
  unfold testCap at p ⊢
  rw [max_eq_right ((lt_max_iff.mp p).resolve_left (lt_irrefl _)).le]
  linarith [e z]

theorem squareChain : Chain testSquare testCap (-1/2,-1/2) (-1/2,-1/2) 4 := by
  let a : Point := (-1/2,-1/2)
  let b : Point := (1/2,-1/2)
  let c : Point := (1/2,1/2)
  let d : Point := (-1/2,1/2)
  have i : a ∈ testSquare := by norm_num [testSquare,a]
  have j : b ∈ testSquare := by norm_num [testSquare,b]
  have k : c ∈ testSquare := by norm_num [testSquare,c]
  have m : d ∈ testSquare := by norm_num [testSquare,d]
  rw [show (4:ℝ)=1+1+(1+1) by norm_num]
  refine ((squareEdge i j ?_ ?_).join (squareEdge j k ?_ ?_)).join
    ((squareEdge k m ?_ ?_).join (squareEdge m i ?_ ?_))
  all_goals first | solve | norm_num [work,a,b,c,d]
                   | intro z; dsimp [side,pairing,a,b,c,d];linarith [le_abs_self z.1,
                      le_abs_self z.2,neg_le_abs z.1,neg_le_abs z.2,
                      le_max_left |z.1| |z.2|,le_max_right |z.1| |z.2|]

theorem optimum_pos : 0<optimum := by
  have p : 0<mass testCap := integral_pos_of_integrable_nonneg_nonzero
    testAdmissible.cont testAdmissible.int testAdmissible.pos
    (x:=(0,0)) (by norm_num [testCap])
  linarith [squareChain.compare testAdmissible squarePlate]

#print axioms squarePlate
#print axioms testAdmissible
#print axioms squareEdge
#print axioms squareChain
#print axioms optimum_pos
end Rhombus
