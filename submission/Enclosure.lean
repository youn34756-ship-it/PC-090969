import LimitSupport

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {z : Point}

def strictlyInside (c : Curve) (z : Point) :=
  ∀ t∈Twice, pairing (c.X t) (c.Y t) (c.z t) z < 0

theorem RimConvergence.halfPlane (l : RimConvergence R φ c) (p : strictlyInside c z)
    (a b : ℝ) (v : a≠0) :
    ∃ t∈Twice, a*z.1+b*z.2 ≤ a*(c.z t).1+b*(c.z t).2 := by
  by_contra! h
  let f := fun t => (c.z t).1-z.1
  let g := fun t => (c.z t).2-z.2
  let w := fun t => a*f t+b*g t
  have i : Continuous f := l.cont.fst.sub continuous_const
  have j : Continuous g := l.cont.snd.sub continuous_const
  have k : Continuous w := (continuous_const.mul i).add (continuous_const.mul j)
  have u : ∀ t∈Twice, w t≠0 := by
    intro t m
    unfold w f g
    linarith [h t m]
  have e : Repeats (fun t => g t/w t) := by
    intro t ht
    simp only [w,f,g,l.closed ht]
  obtain ⟨t,m,q⟩ := interiorMaximum (j.continuousOn.div k.continuousOn u) e
  have fx : HasDerivAt f (-(c.d*c.Y t)) t :=
    ((l.ry.derivative t).const_mul c.d |>.const_sub c.o.1).sub_const _
  have gy : HasDerivAt g (c.d*c.X t) t :=
    ((l.rx.derivative t).const_mul c.d |>.const_add c.o.2).sub_const _
  have r := q.hasDerivAt_eq_zero (gy.div ((fx.const_mul a).add (gy.const_mul b)) (u t m))
  have d := (div_eq_zero_iff.mp r).resolve_right (pow_ne_zero _ (u t m))
  have y : a*c.d*pairing (c.X t) (c.Y t) (c.z t) z = 0 := by
    unfold w f g at d
    unfold pairing
    linarith only [d]
  exact (mul_ne_zero (mul_ne_zero v l.speedGood.ne') (p t m).ne) y

theorem RimConvergence.enclosed (l : RimConvergence R φ c) (p : strictlyInside c z) :
    z∈plate := by
  have f (x : ℝ) : ∃ a : ℝ, |a|=1 ∧ a*x=|x| := by
    rcases le_total 0 x with i|i
    · exact ⟨1,abs_one,by simp [abs_of_nonneg i]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos i]⟩
  obtain ⟨a,r,e⟩ := f z.1
  obtain ⟨b,s,d⟩ := f z.2
  obtain ⟨t,j,w⟩ := l.halfPlane p a (2*b) (abs_pos.mp (by linarith))
  have k := l.inside j
  change |(c.z t).1|+2*|(c.z t).2|≤2 at k
  have u := le_abs_self (a*(c.z t).1)
  have v := le_abs_self (b*(c.z t).2)
  rw [abs_mul,r,one_mul] at u
  rw [abs_mul,s,one_mul] at v
  change |z.1|+2*|z.2|≤2
  linarith

#print axioms RimConvergence.halfPlane
#print axioms RimConvergence.enclosed
end Rhombus
