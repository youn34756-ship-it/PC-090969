import MeshChain

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {u : Point → ℝ} {ε : ℝ}

theorem PlateFunction.lower (f : PlateFunction u) (h : 0≤ε) :
    PlateFunction (lowerBy u ε) := by
  refine ⟨continuous_const.max (f.cont.sub continuous_const),fun _ => le_max_left _ _,?_⟩
  intro z p
  exact f.bound z (by linarith [show 0<u z-ε from (lt_max_iff.mp p).resolve_left (lt_irrefl _)])

theorem PlateFunction.lowerMass (f : PlateFunction u) (h : 0≤ε) :
    mass u ≤ mass (lowerBy u ε)+16*ε := by
  have k := f.lower h
  have j := integrableOn_const (μ:=volume) (C:=ε) boxCompact.measure_lt_top.ne
  have t : (∫ z in slabBox, u z) ≤ ∫ z in slabBox, lowerBy u ε z + ε := by
    apply setIntegral_mono_on f.int.integrableOn (k.int.integrableOn.add j) boxCompact.measurableSet
    exact fun _ _ => sub_le_iff_le_add.mp (le_max_right _ _)
  rw [integral_add k.int.integrableOn j,setIntegral_const,smul_eq_mul,boxArea] at t
  rwa [f.massEq,k.massEq]

theorem meshExists {d B : ℝ} (v : 0<d) (w : 0<B) (e : 0<ε) :
    ∃ (n : ℕ) (h : ℝ), 0<h ∧ node h (n+1) = 1/2 ∧ 4*(d*h)*B≤ε := by
  obtain ⟨n,t⟩ := exists_nat_gt (4*d*B/ε)
  rw [div_lt_iff₀ e] at t
  refine ⟨n,(1/2)/(↑(n+1:ℕ):ℝ),by positivity,?_,?_⟩
  · unfold node
    field_simp
  field_simp
  push_cast
  nlinarith only [t,e,mul_pos v w]

#print axioms PlateFunction.lower
#print axioms PlateFunction.lowerMass
#print axioms meshExists
end Rhombus
