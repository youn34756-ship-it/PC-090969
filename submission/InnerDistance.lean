import NormalCollar

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


variable {z : Point}

def depthPlane (c : Curve) (z : Point) (t : ℝ) :=
  -pairing (c.X t) (c.Y t) (c.z t) z

def depth (c : Curve) (z : Point) := sInf (depthPlane c z '' Twice)

theorem RimConvergence.depthMin (l : RimConvergence R φ c) (z : Point) :
    ∃ t∈Twice, depth c z=depthPlane c z t ∧ ∀ r∈Twice, depth c z≤depthPlane c z r := by
  have f := l.rx.2.1.choose_spec.continuous
  have j := l.ry.2.1.choose_spec.continuous
  have d : Continuous (depthPlane c z) :=
    ((f.mul (continuous_const.sub l.cont.fst)).add (j.mul (continuous_const.sub l.cont.snd))).neg
  obtain ⟨t,i,m⟩ := isCompact_Icc.exists_isMinOn ⟨_,RingEnd⟩ d.continuousOn
  have e : IsLeast (depthPlane c z '' Twice) (depthPlane c z t) := by
    refine ⟨mem_image_of_mem _ i,?_⟩
    rintro _ ⟨r,h,rfl⟩
    exact m h
  exact ⟨t,i,e.csInf_eq,fun r h => e.csInf_eq.le.trans (m h)⟩

theorem RimConvergence.depthPos (l : RimConvergence R φ c) (h : z∈interior (body c)) :
    0<depth c z := by
  obtain ⟨t,i,p,_⟩ := l.depthMin z
  rw [l.interiorEq] at h
  rw [p]
  exact neg_pos.mpr (l.positiveIff.mp h t i)

theorem RimConvergence.depthNonneg (l : RimConvergence R φ c) (h : z∈body c) :
    0≤depth c z := by
  obtain ⟨t,i,p,_⟩ := l.depthMin z
  rw [p]
  exact neg_nonneg.mpr (h t i)

theorem RimConvergence.depthLower (l : RimConvergence R φ c) (h : z∈body c)
    (i : t∈Twice) : depth c z^2≤squareDist (c.z t) z := by
  obtain ⟨_,_,_,p⟩ := l.depthMin z
  apply (pow_le_pow_left₀ (l.depthNonneg h) (p t i) 2).trans
  unfold depthPlane pairing squareDist
  rw [neg_sq]
  have u := sq_nonneg (c.X t*(z.2-(c.z t).2)-c.Y t*(z.1-(c.z t).1))
  linear_combination ((z.1-(c.z t).1)^2+(z.2-(c.z t).2)^2)*(l.unit t i) + u

theorem RimConvergence.distanceCap (l : RimConvergence R φ c) (h : z∈body c)
    {a : ℝ} (p : ∀ t∈Twice, c.g t=a) : envelope c c.g z=a * depth c z := by
  obtain ⟨t,i,e,b⟩ := l.depthMin z
  apply le_antisymm
  · rw [e,←p _ i,depthPlane,mul_neg,←neg_mul]
    exact bodyBound h c.gpos i
  apply toEnvelope
  intro r j
  rw [←p r j]
  apply le_max_of_le_right
  rw [neg_mul,←mul_neg]
  exact mul_le_mul_of_nonneg_left (b _ j) (c.gpos r).le

#print axioms RimConvergence.depthMin
#print axioms RimConvergence.depthPos
#print axioms RimConvergence.depthNonneg
#print axioms RimConvergence.depthLower
#print axioms RimConvergence.distanceCap
end Rhombus
