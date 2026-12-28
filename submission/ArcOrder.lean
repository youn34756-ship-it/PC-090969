import ContactLine

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem sideFlip (a b d : Point) : side a b d= -side a d b := by
  unfold side pairing;ring

theorem RimConvergence.gapForm (l : RimConvergence R φ c) (i : s∈Once)
    (h : contact c s t) (z : Point) :
    side (c.z s) (c.z t) z=tangentGap c s t * pairing (c.X s) (c.Y s) (c.z s) z := by
  simpa only [l.unit _ (oneTurn i),sub_self,zero_mul,add_zero] using sideGap h z

theorem RimConvergence.zeroGap (l : RimConvergence R φ c) (i : s∈Once)
    (h : contact c s t) (e : tangentGap c s t=0) : c.z s=c.z t := by
  have k (a b : ℝ) : side (c.z s) (c.z t) (a,b)=0 := by rw [l.gapForm i h,e,zero_mul]
  have x := k 1 0
  have y := k 0 1
  have z := k 0 0
  simp only [side,pairing] at x y z
  exact Prod.ext (by linarith only [y,z]) (by linarith only [x,z])

theorem RimConvergence.ordered (l : RimConvergence R φ c) {r : ℝ}
    (i : s∈Once) (j : t∈Once) (k : r∈Once) (p : s≤t) (q : t≤r) :
    side (c.z s) (c.z t) (c.z r)≤0 :=
  l.order (oneTurn i) (oneTurn j) (oneTurn k) p q (by linarith [k.2,i.1])

theorem RimConvergence.outsideOrder (l : RimConvergence R φ c) {r : ℝ}
    (i : s∈Once) (j : t∈Once) (k : r∈Once) (p : s≤t) (q : r≤s ∨ t≤r) :
    side (c.z s) (c.z t) (c.z r)≤0 := by
  rcases q with a|a
  · rw [triangular]
    exact l.ordered k i j a p
  exact l.ordered i j k p a

theorem RimConvergence.duplicateLine (l : RimConvergence R φ c) {r : ℝ}
    (i : s∈Once) (j : t∈Once) (k : r∈Once) (p : s<t) (q : r≤s ∨ t≤r)
    (e : c.z s=c.z t) : contact c s r := by
  let a := (c.z r).2-(c.z s).2
  let b := (c.z s).1-(c.z r).1
  let f := fun x => pairing a b (c.z s) (c.z x)
  have z (x) (m : x∈Icc s t) : f x=0 := by
    have n : x∈Once := ⟨i.1.trans m.1,m.2.trans j.2⟩
    have u := l.outsideOrder i n k m.1 (q.imp_right (m.2.trans ·))
    have v := l.outsideOrder n j k m.2 (q.imp_left (·.trans m.1))
    rw [←e,triangular,triangular] at v
    rw [sideFlip] at u
    exact le_antisymm v (neg_nonpos.mp u)
  have d := uniqueDiffOn_Icc p s (left_mem_Icc.mpr p.le)
  have h : HasDerivWithinAt f 0 (Icc s t) s :=
    (hasDerivWithinAt_const _ _ _).congr z (z _ (left_mem_Icc.mpr p.le))
  have w := ((l.pairDerivative a b (c.z s) s).hasDerivWithinAt.derivWithin d).symm.trans
    (h.derivWithin d)
  unfold a b at w
  unfold contact pairing
  apply (mul_right_injective₀ l.speedGood.ne')
  simp only [mul_zero]
  linarith only [w]

#print axioms sideFlip
#print axioms RimConvergence.gapForm
#print axioms RimConvergence.zeroGap
#print axioms RimConvergence.ordered
#print axioms RimConvergence.outsideOrder
#print axioms RimConvergence.duplicateLine
end Rhombus
