import ActivePlane

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem compactThreshold {α : Type} [TopologicalSpace α] {S : Set α} (k : IsCompact S)
    {f : α → ℝ} (u : Continuous f) (p : ∀ x∈S, 0<f x) : ∃ δ>0, ∀ x∈S, δ≤f x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,i,j⟩ := k.exists_isMinOn h u.continuousOn
  exact ⟨_,p x i,fun _ a => j a⟩

theorem RimConvergence.gradAgreement (l : RimConvergence R φ c)
    (i : s∈Twice) (j : t∈Twice) (p : support c s (c.z t)=0) :
    c.grad s = c.grad t := by
  have h : contact c s t := (mul_eq_zero.mp p).resolve_left (neg_ne_zero.mpr (c.gpos s).ne')
  obtain ⟨x,y⟩ := l.sameNormal i j h
  unfold Curve.grad
  rw [x,y,l.contactSlope i j h]

theorem RimConvergence.uniformActive (l : RimConvergence R φ c)
    {ε : ℝ} (e : 0<ε) : ∃ δ>0, ∀ t∈Twice, ∀ z, 0<envelope c c.g z →
      dist z (c.z t)<δ → ∀ s∈Twice, envelope c c.g z=support c s z →
      dist (c.grad s) (c.grad t)<ε := by
  let S := ((Twice ×ˢ (Twice ×ˢ slabBox)) ∩
    {p | envelope c c.g p.2.2=support c p.2.1 p.2.2}) ∩
    {p | ε≤dist (c.grad p.2.1) (c.grad p.1)}
  have k : IsCompact S :=
    ((isCompact_Icc.prod (isCompact_Icc.prod boxCompact)).inter_right
      (isClosed_eq (l.cap.cont.comp continuous_snd.snd) (l.supportCont.comp continuous_snd))).inter_right
        (isClosed_le continuous_const ((l.gradCont.comp continuous_snd.fst).dist
          (l.gradCont.comp continuous_fst)))
  have h (p : ℝ × ℝ × Point) (i : p∈S) : 0<dist p.2.2 (c.z p.1) := by
    rcases p with ⟨t,s,z⟩
    obtain ⟨⟨⟨j,a,_⟩,b⟩,d⟩ := i
    apply dist_pos.mpr
    intro x
    change z=c.z t at x
    subst z
    have w := l.gradAgreement a j (b.symm.trans (envZero _ _ j))
    exact (not_le.mpr e) (d.trans_eq (dist_eq_zero.mpr w))
  obtain ⟨δ,v,w⟩ := compactThreshold k (continuous_snd.snd.dist (l.cont.comp continuous_fst)) h
  refine ⟨δ,v,?_⟩
  intro t i z p q s j a
  exact lt_of_not_ge fun b => (not_le.mpr q) (w (t,s,z)
    ⟨⟨⟨i,j,plateBox (l.cap.bound z p)⟩,a⟩,b⟩)

theorem RimConvergence.boundaryTrace (l : RimConvergence R φ c)
    {ε : ℝ} (e : 0<ε) : ∃ δ>0, ∀ t∈Twice, ∀ z, 0<envelope c c.g z →
      dist z (c.z t)<δ → DifferentiableAt ℝ (envelope c c.g) z →
      dist (fderiv ℝ (envelope c c.g) z) (c.grad t)<ε := by
  obtain ⟨δ,p,q⟩ := l.uniformActive e
  refine ⟨δ,p,?_⟩
  intro t i z u j d
  obtain ⟨s,b,h⟩ := l.active u
  rw [l.activeGrad u b h d]
  exact q t i z u j s b h

#print axioms compactThreshold
#print axioms RimConvergence.gradAgreement
#print axioms RimConvergence.uniformActive
#print axioms RimConvergence.boundaryTrace
end Rhombus
