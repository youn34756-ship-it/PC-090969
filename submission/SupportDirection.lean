import FlatInterval

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def contact (c : Curve) (s t : ℝ) := pairing (c.X s) (c.Y s) (c.z s) (c.z t)=0

theorem RimConvergence.pairDerivative (l : RimConvergence R φ c) (a b : ℝ)
    (o : Point) (t : ℝ) :
    HasDerivAt (fun r => pairing a b o (c.z r)) (a*(-(c.d*c.Y t))+b*(c.d*c.X t)) t :=
  ((((l.ry.derivative t).const_mul c.d |>.const_sub c.o.1).sub_const o.1).const_mul a).add
    ((((l.rx.derivative t).const_mul c.d |>.const_add c.o.2).sub_const o.2).const_mul b)

theorem RimConvergence.perpendicular (l : RimConvergence R φ c) (i : s∈Twice)
    (j : t∈Twice) (h : contact c s t) : c.X s*c.Y t-c.Y s*c.X t = 0 := by
  let f := fun r => pairing (c.X s) (c.Y s) (c.z s) (c.z r)
  have e : ∃ r, 0<r ∧ r<1 ∧ c.z r=c.z t ∧ c.X r=c.X t ∧ c.Y r=c.Y t := by
    by_cases a : t=0
    · subst t
      have p : (0:ℝ)∈Once := left_mem_Icc.mpr (by norm_num)
      exact ⟨_,by norm_num,by norm_num,l.closed p,l.rx.2.2 _ p,l.ry.2.2 _ p⟩
    by_cases b : t=1
    · subst t
      have p : (1/2:ℝ)∈Once := right_mem_Icc.mpr (by norm_num)
      refine ⟨1/2,by norm_num,by norm_num,?_⟩
      simpa only [show (1:ℝ)/2+1/2=1 by norm_num] using
        And.intro (l.closed p).symm (And.intro (l.rx.2.2 _ p).symm (l.ry.2.2 _ p).symm)
    exact ⟨t,j.1.lt_of_ne (Ne.symm a),j.2.lt_of_ne b,rfl,rfl,rfl⟩
  obtain ⟨r,u,v,z,x,y⟩ := e
  have m : IsMaxOn f Twice r := by
    intro a q
    change f a≤f r
    have w : f r=0 := by unfold f;rw [z];exact h
    rw [w];exact l.normals i q
  have d := (m.isLocalMax (Icc_mem_nhds u v)).hasDerivAt_eq_zero
    (l.pairDerivative (c.X s) (c.Y s) (c.z s) r)
  rw [x,y] at d
  apply (mul_eq_zero.mp (show c.d*(c.X s*c.Y t-c.Y s*c.X t)=0 by linarith only [d])).resolve_left
    l.speedGood.ne'

theorem unitDirection {x y u v : ℝ} (p : x^2+y^2=1) (q : u^2+v^2=1) (h : x*v-y*u=0)
    {a b : ℝ} (i : x*a+y*b<0) (j : u*a+v*b<0) : x=u ∧ y=v := by
  let r := x*u+y*v
  have e : r*u=x := by unfold r;linear_combination x*q - v*h
  have f : r*v=y := by unfold r;linear_combination y*q + u*h
  have w : r*(u*a+v*b)<0 := by rw [mul_add,←mul_assoc,e,←mul_assoc r,f];exact i
  have k := pos_of_mul_neg_left w j.le
  rw [←e,←f,mul_pow,mul_pow,←mul_add,q,mul_one] at p
  have d : r=1 := by nlinarith
  rw [d,one_mul] at e f
  exact ⟨e.symm,f.symm⟩

#print axioms RimConvergence.pairDerivative
#print axioms RimConvergence.perpendicular
#print axioms unitDirection
end Rhombus
