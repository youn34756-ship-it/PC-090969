import BoundaryLip

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.slopeLip (l : RimConvergence R φ c) :
    ∃ L>0, ∀ s∈Twice, ∀ t∈Twice,
      |c.g s-c.g t|≤L*dist (c.z s) (c.z t) := by
  obtain ⟨a,p,u⟩ := l.fieldLip (l.lr.2.1.choose_spec.lipschitzOnWith (s:=Twice))
    (fun _ _ h => Real.exp_injective h.2.2.2)
  obtain ⟨B,h⟩ := isCompact_Icc.bddAbove_image (K:=Twice) l.gCont.continuousOn
  have b (t) (i : t∈Twice) : c.g t≤B := h (mem_image_of_mem _ i)
  have w := (c.gpos _).trans_le (b _ RingEnd)
  have k (s) (i : s∈Twice) (t) (j : t∈Twice) :
      c.g s-c.g t≤B*a*dist (c.z s) (c.z t) := by
    have d := Real.add_one_le_exp (c.logG t-c.logG s)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at d
    have f := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (u s i t j)) (c.gpos s).le
    have g := mul_le_mul_of_nonneg_right (b s i) (mul_nonneg p.le (dist_nonneg (x:=c.z s) (y:=c.z t)))
    unfold Curve.g at f g ⊢
    linarith only [d,f,g]
  refine ⟨B*a,by positivity,?_⟩
  intro s i t j
  apply abs_sub_le_iff.mpr
  exact ⟨k s i t j,by rw [dist_comm];exact k t j s i⟩

def squareDist (p q : Point) := (p.1-q.1)^2+(p.2-q.2)^2

theorem squareLower (p q : Point) : dist p q^2 ≤ squareDist p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  unfold squareDist
  rcases le_total |p.1-q.1| |p.2-q.2| with h|h
  · rw [max_eq_right h,sq_abs];exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h,sq_abs];exact le_add_of_nonneg_right (sq_nonneg _)

theorem pairSize (a b : ℝ) (p q : Point) :
    pairing a b p q ≤ (|a|+|b|)*dist p q := by
  unfold pairing
  apply (add_le_add (le_abs_self _) (le_abs_self _)).trans
  rw [abs_mul,abs_mul,add_mul,dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

theorem RimConvergence.tangentError (l : RimConvergence R φ c) :
    ∃ L>0, ∀ s∈Twice, ∀ t∈Twice,
      -pairing (c.X s) (c.Y s) (c.z s) (c.z t) ≤ L*squareDist (c.z s) (c.z t) := by
  obtain ⟨L,h,k⟩ := l.normalLip
  refine ⟨L,h,?_⟩
  intro s i t j
  have e := (pairSize (c.X s-c.X t) (c.Y s-c.Y t) (c.z t) (c.z s)).trans
    (mul_le_mul_of_nonneg_right (k s i t j) dist_nonneg)
  rw [dist_comm (c.z t),mul_assoc,←sq] at e
  have z := e.trans (mul_le_mul_of_nonneg_left (squareLower _ _) h.le)
  have u := l.normals j i
  unfold pairing at u z ⊢
  linarith

#print axioms RimConvergence.slopeLip
#print axioms squareLower
#print axioms pairSize
#print axioms RimConvergence.tangentError
end Rhombus
