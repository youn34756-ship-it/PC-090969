import DistanceReduction

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem axisSpeed {f v : ℝ → ℝ} {d : ℝ} (u : ∀ t, HasDerivAt f (v t) t)
    (w : ∀ t∈Twice, |v t|≤d) (i : s∈Twice) (j : t∈Twice) (p : s<t) :
    |f t-f s|≤d*(t-s) := by
  obtain ⟨r,h,e⟩ := exists_hasDerivAt_eq_slope f v p
    (fun t _ => (u t).continuousAt.continuousWithinAt) (fun r _ => u r)
  rw [eq_div_iff (sub_pos.mpr p).ne'] at e
  rw [←e,abs_mul,abs_of_pos (sub_pos.mpr p)]
  exact mul_le_mul_of_nonneg_right (w r ⟨i.1.trans h.1.le,h.2.le.trans j.2⟩) (sub_pos.mpr p).le

theorem RimConvergence.arcLength (l : RimConvergence R φ c)
    (i : s∈Twice) (j : t∈Twice) (p : s<t) :
    squareDist (c.z s) (c.z t) ≤ 2*c.d^2*(t-s)^2 := by
  have x (r) : HasDerivAt (fun a => (c.z a).1) (-(c.d*c.Y r)) r :=
    (l.ry.derivative r).const_mul c.d |>.const_sub c.o.1
  have y (r) : HasDerivAt (fun a => (c.z a).2) (c.d*c.X r) r :=
    (l.rx.derivative r).const_mul c.d |>.const_add c.o.2
  have a := axisSpeed x (d:=c.d) (fun r h => by
    rw [abs_neg,abs_mul,abs_of_pos l.speedGood]
    exact mul_le_of_le_one_right l.speedGood.le (unitAxes (l.unit _ h)).2) i j p
  have b := axisSpeed y (d:=c.d) (fun r h => by
    rw [abs_mul,abs_of_pos l.speedGood]
    exact mul_le_of_le_one_right l.speedGood.le (unitAxes (l.unit _ h)).1) i j p
  have v := add_le_add (pow_le_pow_left₀ (abs_nonneg _) a 2) (pow_le_pow_left₀ (abs_nonneg _) b 2)
  simp only [sq_abs] at v
  unfold squareDist
  linarith only [v]

theorem squareSwap (x y : Point) : squareDist x y=squareDist y x := by
  unfold squareDist;ring

theorem RimConvergence.quadratic (l : RimConvergence R φ c) :
    ∃ K>0, ∀ s∈Twice, ∀ t∈Twice, depthPlane c (c.z s) t ≤ K*(t-s)^2 := by
  obtain ⟨L,p,w⟩ := l.tangentError
  have u := l.speedGood
  refine ⟨L*(2*c.d^2),by positivity,?_⟩
  intro s i t j
  apply (w t j s i).trans
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ p.le
  rcases lt_trichotomy s t with a|a|a
  · rw [squareSwap];exact l.arcLength i j a
  · simp [a,squareDist]
  rw [show (t-s)^2=(s-t)^2 by ring]
  exact l.arcLength j i a

#print axioms axisSpeed
#print axioms RimConvergence.arcLength
#print axioms squareSwap
#print axioms RimConvergence.quadratic
end Rhombus
