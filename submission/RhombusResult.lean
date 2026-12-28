import LocalRigidity

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

/-- Equality at the auxiliary optimum would force cubic loss on every free arc. -/
theorem RimConvergence.forcedCubic {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}
    (l : RimConvergence R φ c) (eq : pressure*optimum=10) : cubicLoss c := by
  intro t i j
  obtain ⟨a,b,p,q,r,s,m,δ,d,k⟩ := l.chooseArc i j
  exact ⟨a,b,p,q,r,s,l.cubicOnArc eq (q.trans r).le d k⟩

theorem strictPressure : pressure*optimum<10 := by
  apply pressureUpper.lt_of_ne
  intro e
  obtain ⟨R,φ,c,l⟩ := extremalExists
  exact l.notCubicLoss (l.forcedCubic e)

/-- PC-90969. The smooth clamped collapse pressure is strictly below the
    infimum over all finite polygonal caps, with no bound on face count. -/
theorem pc90969 : pressure < capValue :=
  ((lt_div_iff₀ optimum_pos).mpr strictPressure).trans_le Example.capValueLower

/-- The same strict inequality with both objective functions displayed. -/
theorem pc90969_expanded :
    sInf {r : ℝ | ∃ u : Point → ℝ, TestVelocity u ∧
      r=5*(∫ x in omega, (hess u x).nuclear)/(∫ x, u x)} <
    sInf (range fun v : Cap => 5*((v.folds.map Hinge.cost).sum+
      (v.rim.map Face.outerCost).sum)/(∫ x, v.u x)) := by
  have e : {r : ℝ | ∃ u : Point → ℝ, TestVelocity u ∧
      r=5*(∫ x in omega, (hess u x).nuclear)/(∫ x, u x)}=smoothRatios := by
    ext r
    constructor
    · rintro ⟨u,k,rfl⟩
      exact ⟨u,k,by rw [k.energyOnPlate];rfl⟩
    rintro ⟨u,k,rfl⟩
    exact ⟨u,k,by rw [k.energyOnPlate];rfl⟩
  rw [e]
  exact pc90969

#print axioms RimConvergence.forcedCubic
#print axioms strictPressure
#print axioms pc90969
#print axioms pc90969_expanded
end Rhombus
