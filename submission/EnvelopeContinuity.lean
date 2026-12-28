import Envelope

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {g : ℝ → ℝ}

theorem unitAxes {a b : ℝ} (p : a^2+b^2=1) : |a|≤1 ∧ |b|≤1 := by
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem pairDiff {a b : ℝ} (h : a^2+b^2=1) (o p q : Point) :
    |pairing a b o p-pairing a b o q|≤2*dist p q := by
  obtain ⟨u,v⟩ := unitAxes h
  rw [show pairing a b o p-pairing a b o q = a*(p.1-q.1)+b*(p.2-q.2) by unfold pairing;ring]
  apply (abs_add_le _ _).trans
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) u).trans (le_max_left _ _))
    ((mul_le_of_le_one_left (abs_nonneg _) v).trans (le_max_right _ _))

theorem RimConvergence.envLip (l : RimConvergence R φ c) (k : Continuous g) :
    ∃ K, LipschitzWith K (envelope c g) := by
  obtain ⟨B,h⟩ := isCompact_Icc.bddAbove_image (K:=Twice) k.abs.continuousOn
  have b (t) (j : t∈Twice) : |g t|≤B := h (mem_image_of_mem _ j)
  have w := (abs_nonneg _).trans (b _ RingEnd)
  have u (p q : Point) : envelope c g p-envelope c g q ≤ 2*B*dist p q := by
    obtain ⟨t,i,e⟩ := l.attain k q
    rw [e]
    apply le_trans (sub_le_sub_right (fromEnvelope c g p i) _)
    have v : -g t*pairing (c.X t) (c.Y t) (c.z t) p -
        -g t*pairing (c.X t) (c.Y t) (c.z t) q ≤ 2*B*dist p q := by
      rw [←mul_sub]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_neg]
      exact (mul_le_mul (b t i) (pairDiff (l.unit t i) _ p q) (abs_nonneg _) w).trans
        (le_of_eq (by ring))
    unfold face
    rw [sub_le_iff_le_add]
    apply max_le
    · exact add_nonneg (by positivity) (le_max_left _ _)
    linarith only [v,le_max_right (0:ℝ) (-g t*pairing (c.X t) (c.Y t) (c.z t) q)]
  refine ⟨(2*B).toNNReal,LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity),abs_le]
  have t := u q p
  rw [dist_comm q p] at t
  exact ⟨by linarith,u p q⟩

theorem RimConvergence.plateEnvelope (l : RimConvergence R φ c) (k : Continuous g)
    (v : ∀ t∈Twice, 0<g t) : PlateFunction (envelope c g) :=
  ⟨(l.envLip k).choose_spec.continuous,envPos _ _,fun _ h => l.enclosed (envStrict h v)⟩

#print axioms unitAxes
#print axioms pairDiff
#print axioms RimConvergence.envLip
#print axioms RimConvergence.plateEnvelope
end Rhombus
