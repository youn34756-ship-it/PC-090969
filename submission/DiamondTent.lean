import Diamond

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

namespace Example

theorem tentConcave : ConcaveOn ℝ (insideFaces walls) tent := by
  have k (x y : Point) {a b : ℝ} (i : 0≤a) (j : 0≤b) :
      |(a • x+b • y).1|+|(a • x+b • y).2| ≤ a*(|x.1|+|x.2|)+b*(|y.1|+|y.2|) := by
    have h (s t : ℝ) : |a*s+b*t|≤a*|s|+b*|t| := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg i,abs_of_nonneg j]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [h x.1 y.1,h x.2 y.2]
  constructor
  · intro x u y v a b i j h
    apply (baseEq _).mpr
    linarith only [h,k x y i j,mul_le_mul_of_nonneg_left ((baseEq _).mp u) i,
      mul_le_mul_of_nonneg_left ((baseEq _).mp v) j]
  intro x u y v a b i j h
  rw [smul_eq_mul,smul_eq_mul,tent,tent,tent,max_eq_right (sub_nonneg.mpr ((baseEq _).mp u)),
    max_eq_right (sub_nonneg.mpr ((baseEq _).mp v))]
  apply le_max_of_le_right
  linarith only [h,k x y i j]

theorem tentZero (z : Point) (i : z∈frontier (insideFaces walls)) : tent z=0 := by
  have v : 1≤|z.1|+|z.2| := by
    by_contra! j
    have t : IsOpen {p : Point | |p.1|+|p.2|<1} := isOpen_lt (by fun_prop) continuous_const
    have k : {p : Point | |p.1|+|p.2|<1} ⊆ insideFaces walls :=
      fun p h => (baseEq _).mpr (le_of_lt h)
    exact i.2 (interior_maximal k t j)
  exact max_eq_left (sub_nonpos.mpr v)

theorem tentOutside (z : Point) (i : z∉insideFaces walls) : tent z=0 :=
  max_eq_left (sub_nonpos.mpr (lt_of_not_ge (mt (baseEq _).mpr i)).le)

def sector (p q : Point) (f : Plane) : Panel :=
  ⟨[⟨p,q,f⟩,⟨q,0,f⟩,⟨0,p,f⟩],f⟩

def pieces := [sector A B P,sector B C Q,sector C D R,sector D A S]
def joints : List Hinge :=
  [⟨⟨B,0,P⟩,Q⟩,⟨⟨C,0,Q⟩,R⟩,⟨⟨D,0,R⟩,S⟩,⟨⟨A,0,S⟩,P⟩]

theorem sectorWalk (p q : Point) (f : Plane) :
    Walk p (sector p q f).walls p :=
  .cons ⟨p,q,f⟩ (.cons ⟨q,0,f⟩ (.cons ⟨0,p,f⟩ (.nil _)))

theorem incidence : (pieces.flatMap Panel.walls).Perm (joints.flatMap Hinge.sides ++ walls) := by
  let e : ℕ → Face
    | 0 => ⟨A,B,P⟩
    | 1 => ⟨B,0,P⟩
    | 2 => ⟨0,A,P⟩
    | 3 => ⟨B,C,Q⟩
    | 4 => ⟨C,0,Q⟩
    | 5 => ⟨0,B,Q⟩
    | 6 => ⟨C,D,R⟩
    | 7 => ⟨D,0,R⟩
    | 8 => ⟨0,C,R⟩
    | 9 => ⟨D,A,S⟩
    | 10 => ⟨A,0,S⟩
    | _ => ⟨0,D,S⟩
  have p : ([0,1,2,3,4,5,6,7,8,9,10,11] : List ℕ).Perm [1,5,4,8,7,11,10,2,0,3,6,9] := by decide
  exact p.map e

end Example

#print axioms Example.tentConcave
#print axioms Example.tentZero
#print axioms Example.tentOutside
#print axioms Example.sectorWalk
#print axioms Example.incidence
end Rhombus
