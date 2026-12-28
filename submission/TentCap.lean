import TentPanels

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

namespace Example

theorem checks : ∀ p∈pieces, p.Valid tent (insideFaces walls) := by
  simp [pieces,sectorP,sectorQ,sectorR,sectorS]

theorem cover (z : Point) (j : z∈insideFaces walls) : ∃ p∈pieces, z∈p.region := by
  rw [baseEq] at j
  rcases le_total 0 z.1 with x|x <;> rcases le_total 0 z.2 with y|y
  · rw [abs_of_nonneg x,abs_of_nonneg y] at j
    refine ⟨sector A B P,by simp [pieces],?_⟩
    simp [Panel.region,insideFaces,sector,side,pairing,A,B]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [abs_of_nonneg x,abs_of_nonpos y] at j
    refine ⟨sector D A S,by simp [pieces],?_⟩
    simp [Panel.region,insideFaces,sector,side,pairing,D,A]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [abs_of_nonpos x,abs_of_nonneg y] at j
    refine ⟨sector B C Q,by simp [pieces],?_⟩
    simp [Panel.region,insideFaces,sector,side,pairing,B,C]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [abs_of_nonpos x,abs_of_nonpos y] at j
    refine ⟨sector C D R,by simp [pieces],?_⟩
    simp [Panel.region,insideFaces,sector,side,pairing,C,D]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem interiorTest {p : Panel} (i : p∈pieces) {z : Point} (h : z∈interior p.region) :
    ∀ e∈p.walls, side e.a e.b z<0 := fun _ j => (checks _ i).polygon.strictSide j h

theorem pairwise : pieces.Pairwise (fun p q => Disjoint (interior p.region) (interior q.region)) := by
  simp only [pieces,List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq]
  repeat' apply And.intro
  all_goals try simp
  all_goals
    apply Set.disjoint_left.mpr
    intro z i j
    have a := interiorTest (by simp [pieces]) i
    have b := interiorTest (by simp [pieces]) j
    simp [sector,side,pairing,A,B,C,D] at a b
    linarith

def exampleCap : Cap where
  rim := walls
  cells := pieces
  folds := joints
  u := tent
  polygon := diamond
  inside := diamondPlate
  valid := checks
  cover := cover
  disjoint := pairwise
  incidence := incidence
  cont := by unfold tent;fun_prop
  concave := tentConcave
  zero := tentZero
  outside := tentOutside
  nonzero := ⟨0,by norm_num [tent]⟩

theorem capValueLower : 10/optimum ≤ capValue := by
  apply le_csInf (show (range Cap.quotient).Nonempty from ⟨_,mem_range_self exampleCap⟩)
  rintro _ ⟨v,rfl⟩
  exact v.lower

end Example

#print axioms Example.checks
#print axioms Example.cover
#print axioms Example.interiorTest
#print axioms Example.pairwise
#print axioms Example.capValueLower
end Rhombus
