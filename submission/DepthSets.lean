import ClosedVariation

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


def levelCore (c : Curve) (t : ℝ) : Set Point :=
  {z | ∀ s∈Twice, pairing (c.X s) (c.Y s) (c.z s) z≤ -t}

theorem levelClosed (c : Curve) (t : ℝ) : IsClosed (levelCore c t) := by
  rw [show levelCore c t=⋂ s∈Twice, {z | pairing (c.X s) (c.Y s) (c.z s) z≤ -t} by
    ext; simp [levelCore]]
  exact isClosed_biInter fun _ _ => isClosed_le (by unfold pairing;fun_prop) continuous_const

theorem levelConvex (c : Curve) (t : ℝ) : Convex ℝ (levelCore c t) := by
  intro p i q j x y a b e r h
  rw [pairAffine _ _ _ _ _ e]
  apply (add_le_add (mul_le_mul_of_nonneg_left (i r h) a)
    (mul_le_mul_of_nonneg_left (j r h) b)).trans
  rw [←add_mul,e,one_mul]

theorem levelBody (c : Curve) (p : 0≤t) : levelCore c t⊆body c :=
  fun _ i _ h => (i _ h).trans (neg_nonpos.mpr p)

theorem RimConvergence.levelCompact (l : RimConvergence R φ c) (p : 0≤t) :
    IsCompact (levelCore c t) :=
  l.compactBody.of_isClosed_subset (levelClosed _ _) (levelBody _ p)

theorem RimConvergence.levelEq (l : RimConvergence R φ c) (p : 0≤t) :
    levelCore c t=body c ∩ {z | t≤depth c z} := by
  ext z
  obtain ⟨r,i,h,d⟩ := l.depthMin z
  constructor
  · intro m
    refine ⟨levelBody _ p m,?_⟩
    change t ≤ depth c z
    rw [h,depthPlane]
    exact le_neg.mpr (m r i)
  rintro ⟨_,e⟩ s j
  exact le_neg.mpr ((show t≤depth c z from e).trans (d s j))

def drift (z : Point) (a b t : ℝ) : Point := (z.1+t*a,z.2+t*b)

theorem RimConvergence.roll (l : RimConvergence R φ c) (p : 0≤t)
    (i : z∈levelCore c t) (u : a^2+b^2=1) : drift z a b t∈body c := by
  intro r j
  have m : c.X r*a+c.Y r*b ≤ 1 := by
    nlinarith [l.unit r j,sq_nonneg (c.X r-a),sq_nonneg (c.Y r-b)]
  have d := i r j
  simp only [pairing,drift] at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_left m p]

theorem RimConvergence.projPeak (l : RimConvergence R φ c) (m : z∈body c)
    (u : a^2+b^2=1) : ∃ s∈Once, proj a b z ≤ proj a b (c.z s) := by
  have k : Continuous (proj a b) := by unfold proj;fun_prop
  obtain ⟨w,i,d⟩ := l.compactBody.exists_isMaxOn ⟨z,m⟩ k.continuousOn
  have e : w∈frontier (body c) := by
    rw [frontier,(bodyClosed c).closure_eq]
    refine ⟨i,?_⟩
    intro j
    have v := d.isLocalMax (mem_interior_iff_mem_nhds.mp j)
    let f := drift w a b
    have q : Continuous f := by unfold f drift;fun_prop
    have h : IsLocalMax (proj a b) (f 0) := by simpa [f,drift] using v
    have r : proj a b ∘ f = fun x => proj a b w+x := by
      funext x
      simp only [Function.comp_apply,proj,f,drift]
      linear_combination x*u
    have y := h.comp_continuous q.continuousAt
    rw [r] at y
    exact one_ne_zero (y.hasDerivAt_eq_zero ((hasDerivAt_id' (0:ℝ)).const_add _))
  rw [l.rimEq] at e
  obtain ⟨s,h,rfl⟩ := e
  exact ⟨s,Ico_subset_Icc_self h,d m⟩

#print axioms levelClosed
#print axioms levelConvex
#print axioms levelBody
#print axioms RimConvergence.levelCompact
#print axioms RimConvergence.levelEq
#print axioms RimConvergence.roll
#print axioms RimConvergence.projPeak
end Rhombus
