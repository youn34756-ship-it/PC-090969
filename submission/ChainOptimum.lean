import ChainBounds

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def achievable : Set ℝ :=
  insert 0 {r | ∃ (u : Point → ℝ), ∃ S a D, PlateFunction u ∧ S ⊆ plate ∧
    Chain S u a a D ∧ 0<D ∧ r=mass u/D}

def optimum := sSup achievable

theorem boxArea : volume.real slabBox=16 := by
  change ((volume.prod volume) (Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
  norm_num

variable {a : Point} {S : Set Point} {u : Point → ℝ} {D : ℝ}

theorem PlateFunction.massEq (f : PlateFunction u) : mass u=∫ z in slabBox, u z := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z h
  exact le_antisymm (not_lt.mp fun p => h (plateBox (f.bound z p))) (f.pos z)

theorem Chain.upper (j : Chain S u a a D) (f : PlateFunction u) :
    mass u ≤ 32*D := by
  rw [f.massEq]
  have t := setIntegral_mono_on f.int.integrableOn
    (integrableOn_const (C:=2*D) boxCompact.measure_lt_top.ne) boxCompact.measurableSet
    (fun z _ => j.height z)
  rw [setIntegral_const,smul_eq_mul,boxArea] at t
  linarith

theorem ratioBound : BddAbove achievable := by
  refine ⟨32,?_⟩
  intro t k
  rcases k with rfl|⟨u,S,a,D,f,_,j,p,rfl⟩
  · norm_num
  exact (div_le_iff₀ p).mpr (j.upper f)

theorem optimum_nonneg : 0≤optimum := le_csSup ratioBound (mem_insert _ _)

theorem Chain.compare (j : Chain S u a a D) (f : PlateFunction u) (k : S ⊆ plate) :
    mass u ≤ optimum*D := by
  rcases j.energy.eq_or_lt with d|d
  · have t := j.upper f
    rw [←d,mul_zero] at t ⊢
    exact t
  apply (div_le_iff₀ d).mp
  exact le_csSup ratioBound (Or.inr ⟨u,S,a,D,f,k,j,d,rfl⟩)

#print axioms boxArea
#print axioms PlateFunction.massEq
#print axioms Chain.upper
#print axioms ratioBound
#print axioms optimum_nonneg
#print axioms Chain.compare
end Rhombus
