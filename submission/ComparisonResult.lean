import GlobalSlack

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

theorem pressureLt63 : pressure<63 := by
  apply lt_of_mul_lt_mul_right _ optimum_pos.le
  exact pressureUpper.trans_lt optimumLower

theorem pressureBetween :
    pressure≤10/optimum ∧ 10/optimum≤capValue ∧ 10/optimum<63 :=
  ⟨(le_div_iff₀ optimum_pos).mpr pressureUpper,Example.capValueLower,
    (div_lt_iff₀ optimum_pos).mpr optimumLower⟩

/-- Consequences any putative equality must satisfy. -/
theorem equalityConsequences (e : pressure=capValue) :
    pressure*optimum=10 ∧
    ∃ R φ c, RimConvergence R φ c ∧ mass (envelope c c.g)=optimum ∧
    ¬freeConstancy c ∧ ¬cubicLoss c ∧
    (∀ v ψ, SmoothField ψ → (∀ x, 0≤ψ x) →
      (∫ x, envelope c c.g x*dir (dir ψ v) v x)≤boundaryPair c v ψ) ∧
    (∀ h>0, ∀ ψ, SmoothField ψ → (∀ x, 0≤ψ x) → fitsScale ψ h →
      (1+2*h)^2*(∫ x, saved c ψ x) ≤ (8*h+8*h^2)*mass ψ) := by
  have j := Example.capValueLower
  rw [←e] at j
  have w := le_antisymm pressureUpper ((div_le_iff₀ optimum_pos).mp j)
  obtain ⟨R,φ,c,l⟩ := extremalExists
  exact ⟨w,R,φ,c,l,l.envelopeExact.1,l.freeSlopeVaries,l.notCubicLoss,
    fun v _ k p => l.weakBound k p v,fun _ a _ k p f => l.globalSlack k p a f w⟩

#print axioms pressureLt63
#print axioms pressureBetween
#print axioms equalityConsequences
end Rhombus
