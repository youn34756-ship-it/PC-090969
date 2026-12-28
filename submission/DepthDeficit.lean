import ArcLength

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def deficit (c : Curve) (r s : ℝ) := r*c.g s - envelope c c.g (inward c s r)

theorem RimConvergence.defCont (l : RimConvergence R φ c) (r : ℝ) :
    Continuous (deficit c r) :=
  (continuous_const.mul l.gCont).sub (l.cap.cont.comp
    ((l.cont.fst.sub (continuous_const.mul l.rx.2.1.choose_spec.continuous)).prodMk
      (l.cont.snd.sub (continuous_const.mul l.ry.2.1.choose_spec.continuous))))

theorem RimConvergence.defPos (l : RimConvergence R φ c) {r : ℝ} (p : 0≤r)
    (i : s∈Twice) : 0≤deficit c r s := by
  apply sub_nonneg.mpr
  apply (fromEnvelope _ _ _ i).trans
  apply max_le (mul_nonneg p (c.gpos _).le)
  rw [inwardPair,normalDot,←sq,←sq,l.unit _ i]
  simp only [pairing,sub_self,mul_zero,add_zero];exact le_of_eq (by ring)

theorem RimConvergence.defGap (l : RimConvergence R φ c) :
    ∃ K>0, ∀ s∈Twice, ∀ t∈Twice, ∀ r, 0<r →
    r*|c.g s-c.g t| ≤ deficit c r s+deficit c r t+K*(t-s)^2 := by
  obtain ⟨L,p,w⟩ := l.quadratic
  obtain ⟨B,h⟩ := isCompact_Icc.bddAbove_image (K:=Twice) l.gCont.continuousOn
  have b (t) (i : t∈Twice) : c.g t≤B := h (mem_image_of_mem _ i)
  have u := (c.gpos _).trans_le (b _ RingEnd)
  have v (s) (i : s∈Twice) (t) (j : t∈Twice) (r : ℝ) (q : 0<r) :
      r*(c.g s-c.g t) ≤ deficit c r s+B*L*(t-s)^2 := by
    have f : envelope c c.g (inward c s r) ≤ r*c.g t+B*L*(t-s)^2 := by
      apply (fromEnvelope _ _ _ j).trans
      have e := c.gpos t
      apply max_le (by positivity)
      rw [inwardPair]
      have a := mul_le_mul_of_nonneg_left (w s i t j) e.le
      unfold depthPlane at a
      linarith only [a,mul_le_mul_of_nonneg_right (b t j) (mul_nonneg p.le (sq_nonneg (t-s))),
        mul_le_mul_of_nonneg_left (l.dotBounds i j).2 (mul_pos q e).le]
    unfold deficit;linarith
  refine ⟨B*L,by positivity,?_⟩
  intro s i t j r q
  rcases le_total (c.g t) (c.g s) with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith only [v s i t j r q,l.defPos q.le j]
  rw [abs_of_nonpos (sub_nonpos.mpr a)]
  linarith only [v t j s i r q,l.defPos q.le i]

#print axioms RimConvergence.defCont
#print axioms RimConvergence.defPos
#print axioms RimConvergence.defGap
end Rhombus
