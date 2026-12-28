import GridCauchy

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {F : ℕ → ℝ → ℝ} {B C : ℝ}

def RimLimit (F : ℕ → ℝ → ℝ) (φ : ℕ → ℕ) (g : ℝ → ℝ) :=
  StrictMono φ ∧ IntegrableOn g Rim ∧
  Tendsto (fun j => ∫ t in Rim, |F (φ j) t-g t|) atTop (𝓝 0) ∧
  ∀ᵐ t ∂volume.restrict Rim, Tendsto (fun j => F (φ j) t) atTop (𝓝 (g t))

theorem ArcControl.compact (h : ArcControl F B C) :
    ∃ φ g, RimLimit F φ g := by
  obtain ⟨φ,u,v⟩ := h.diagonal
  let a := fun j => Integrable.toL1 (F (φ j)) (h.ints (φ j))
  have r (j) : ⇑(a j) =ᵐ[volume.restrict Rim] F (φ j) := (h.ints (φ j)).coeFn_toL1
  have t : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨N,w⟩ := h.cauchy u v e
    refine ⟨N,?_⟩
    intro j b k c
    rw [L1.dist_eq_integral_dist]
    apply lt_of_eq_of_lt _ (w j b k c)
    apply integral_congr_ae
    filter_upwards [r j,r k] with x m n
    rw [Real.dist_eq,m,n]
  obtain ⟨g,p⟩ := cauchySeq_tendsto_of_complete t
  obtain ⟨ψ,q,z⟩ := (tendstoInMeasure_of_tendsto_Lp p).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ,g,u.comp q,L1.integrable_coeFn g,?_,?_⟩
  · have d := (tendsto_iff_dist_tendsto_zero.mp p).comp q.tendsto_atTop
    refine d.congr' (Eventually.of_forall ?_)
    intro i
    simp only [Function.comp_apply,L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [r (ψ i)] with x m
    rw [Real.dist_eq,m]
  filter_upwards [z,ae_all_iff.mpr r] with x m n
  exact m.congr' (Eventually.of_forall fun i => n (ψ i))

#print axioms ArcControl.compact
end Rhombus
