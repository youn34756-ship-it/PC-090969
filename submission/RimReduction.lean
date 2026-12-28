import SlopeDifference

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def cubicLoss (c : Curve) :=
  ∀ t∈Ioo (0:ℝ) 1, |(c.z t).1|+2*|(c.z t).2|<2 →
    ∃ a b, 0≤a ∧ a<t ∧ t<b ∧ b≤1 ∧ smallDeficit c a b

theorem RimConvergence.localConstancy (l : RimConvergence R φ c) (h : cubicLoss c) :
    freeConstancy c := by
  intro t i p
  obtain ⟨a,b,m,u,v,n,d⟩ := h t i p
  filter_upwards [Ioo_mem_nhds u v] with r j
  rcases le_total t r with e|e
  · exact l.slopeDifference m n u.le e j.2 d
  exact (l.slopeDifference m n j.1.le e v d).symm

/-- Structural conclusion for an efficient polygon family. The last assertion
    is an implication. Establishing cubic loss from a variational principle
    requires a separate argument. -/
theorem Efficient.rimLimit (k : Efficient R) :
    ∃ φ c, RimConvergence R φ c ∧ IsCompact (body c) ∧ Convex ℝ (body c) ∧
    body c ⊆ plate ∧ (interior (body c)).Nonempty ∧
    BijOn c.z (Ico 0 (1/2)) (frontier (body c)) ∧
    ConcaveOn ℝ (body c) (envelope c c.g) ∧
    mass (envelope c c.g)=optimum ∧ c.d*swept 0 c.g (1/2)=1 ∧
    (∃ ρ>0, ∀ δ, δ≤ρ → BijOn (tube c) (band δ) (collar c δ)) ∧
    (∀ ε>0, ∃ δ>0, ∀ t∈Twice, ∀ z, 0<envelope c c.g z →
      dist z (c.z t)<δ → DifferentiableAt ℝ (envelope c c.g) z →
      dist (fderiv ℝ (envelope c c.g) z) (c.grad t)<ε) ∧
    (cubicLoss c → (∀ t∈Twice, c.g t=c.g 0) ∧
      (∀ z∈body c, envelope c c.g z=c.g 0 * depth c z) ∧
      innerVolume c=optimum*(c.d/2)) := by
  obtain ⟨φ,c,l⟩ := k.extract
  refine ⟨φ,c,l,l.compactBody,bodyConvex _,l.inPlate,?_,l.bijectiveRim,
    capConcave _ c.gpos,l.envelopeExact.1,l.envelopeExact.2,l.collarChart,
    fun _ e => l.boundaryTrace e,?_⟩
  · rw [l.interiorEq]
    exact l.interiorPoint
  intro p
  have d := l.localConstancy p
  exact ⟨l.constantSlope d,fun _ m => l.distanceCap m (l.constantSlope d),l.distanceVolume d⟩

#print axioms RimConvergence.localConstancy
#print axioms Efficient.rimLimit
end Rhombus
