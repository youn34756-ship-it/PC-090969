import FormOrder

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

def boundaryWeight (c : Curve) (ψ : Point → ℝ) :=
  ∫ s in Ico (0:ℝ) (1/2), c.d*c.g s*ψ (c.z s)

theorem RimConvergence.boundaryCost (l : RimConvergence R φ c) :
    boundaryWeight c (fun _ => 1)=1 := by
  simp only [boundaryWeight,mul_one,integral_const_mul]
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc,←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact l.envelopeExact.2

theorem RimConvergence.boundarySum (l : RimConvergence R φ c) (k : Continuous ψ) (v : Point) :
    boundaryPair c v ψ+boundaryPair c (-v.2,v.1) ψ=boundaryWeight c ψ*(v.1^2+v.2^2) := by
  have i := k.comp l.cont
  rw [boundaryPair,boundaryPair,←integral_add (l.densityInt _ i) (l.densityInt _ i),
    boundaryWeight,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t j
  have e := l.unit t (oneTurn (Ico_subset_Icc_self j))
  simp only [density,dotN,proj,Function.comp_apply]
  linear_combination c.d*c.g t*ψ (c.z t)*(v.1^2+v.2^2)*e

theorem RimConvergence.boundaryNonneg (l : RimConvergence R φ c)
    (p : ∀ x, 0≤ψ x) (v : Point) : 0≤boundaryPair c v ψ := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (mul_nonneg (mul_pos l.speedGood (c.gpos _)).le (sq_nonneg _)) (p _)

theorem RimConvergence.localEnergy (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (A : Form)
    (e : ∀ v, A.eval v=∫ x, envelope c c.g x*dir (dir ψ v) v x) :
    A.nuclear≤2*boundaryWeight c ψ-A.tr := by
  have r := l.boundarySum k.diff.continuous
  have t : boundaryPair c ex ψ+boundaryPair c ey ψ=boundaryWeight c ψ := by
    simpa [ex,ey] using r ex
  rw [←t]
  exact A.energyBound (fun v => boundaryPair c v ψ) (l.boundaryNonneg p)
    (fun v => (e v).trans_le (l.weakBound k p v)) (fun v => by rw [t]; exact r v)

#print axioms RimConvergence.boundaryCost
#print axioms RimConvergence.boundarySum
#print axioms RimConvergence.boundaryNonneg
#print axioms RimConvergence.localEnergy
end Rhombus
