import DistanceCost

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


def roof (z : Point) := max ((|z.1|+2*|z.2|)/2)
  (max (25*(|z.1|+|z.2|)/39) (5*(3*|z.1|+|z.2|)/21))

def basePoly := {z : Point | roof z≤1}
def pyramid (z : Point) := max 0 (1-roof z)

theorem roofContinuous : Continuous roof := by unfold roof;fun_prop
theorem roofPos (z : Point) : 0≤roof z :=
  le_trans (by positivity) (le_max_left _ _)

theorem baseIff : z∈basePoly ↔
    |z.1|+2*|z.2|≤2 ∧ |z.1|+|z.2|≤39/25 ∧ 3*|z.1|+|z.2|≤21/5 := by
  change roof z≤1 ↔ _
  rw [roof,max_le_iff,max_le_iff]
  constructor <;> rintro ⟨i,j,k⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem baseInside : basePoly⊆plate := fun _ i => (baseIff.mp i).1

theorem baseCompact : IsCompact basePoly :=
  boxCompact.of_isClosed_subset (isClosed_le roofContinuous continuous_const)
    (baseInside.trans plateBox)

theorem pyramidAdmissible : PlateFunction pyramid := by
  refine ⟨continuous_const.max (continuous_const.sub roofContinuous),fun _ => le_max_left _ _,?_⟩
  intro z p
  exact baseInside (sub_pos.mp ((lt_max_iff.mp p).resolve_left (lt_irrefl _))).le

theorem roofScale (p : 0≤t) (z : Point) : roof (t • z)=t*roof z := by
  simp only [roof,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg p,
    mul_max_of_nonneg _ _ p]
  congr 1
  · ring
  congr 1 <;> ring

theorem baseSpan : Prod.fst '' basePoly=Icc ((0:ℝ)-35/25) (0+35/25) := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    have i := (baseIff.mp h).2.2
    dsimp only at i ⊢
    constructor <;> linarith [le_abs_self a,neg_le_abs a,abs_nonneg b]
  intro h
  have e : |x|≤35/25 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨(x,0),baseIff.mpr ?_,rfl⟩
  simp only [abs_zero]
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms roofContinuous
#print axioms roofPos
#print axioms baseIff
#print axioms baseInside
#print axioms baseCompact
#print axioms pyramidAdmissible
#print axioms roofScale
#print axioms baseSpan
end Rhombus
