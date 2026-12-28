import PlateContact

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def freeConstancy (c : Curve) :=
  ∀ t∈Ioo (0:ℝ) 1, |(c.z t).1|+2*|(c.z t).2|<2 → ∀ᶠ r in 𝓝 t, c.g r=c.g t

def innerVolume (c : Curve) := ∫ z in body c, depth c z

theorem RimConvergence.constantSlope (l : RimConvergence R φ c) (h : freeConstancy c) :
    ∀ t∈Twice, c.g t=c.g 0 := by
  have f := plateauLevels l.gCont l.wallsFinite (by
    intro t i p
    have v : |(c.z t).1|+2*|(c.z t).2|≤2 := l.inside (Ioo_subset_Icc_self i)
    exact h t i (v.lt_of_ne fun e => p ⟨t,⟨i,e⟩,rfl⟩))
  exact fun _ i => finiteImageConstant l.gCont f i (left_mem_Icc.mpr zero_le_one)

theorem RimConvergence.constantWork (l : RimConvergence R φ c) (h : freeConstancy c) :
    c.g 0*(c.d/2)=1 := by
  have k : EqOn c.g (fun _ => c.g 0) (Ioc 0 (1/2)) :=
    fun _ i => l.constantSlope h _ (oneTurn (Ioc_subset_Icc_self i))
  have e := l.envelopeExact.2
  rw [swept,setIntegral_congr_fun measurableSet_Ioc k,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (by norm_num),smul_eq_mul] at e
  linarith

theorem RimConvergence.distanceVolume (l : RimConvergence R φ c) (h : freeConstancy c) :
    innerVolume c=optimum*(c.d/2) := by
  have k : EqOn (envelope c c.g) (fun z => c.g 0*depth c z) (body c) :=
    fun _ i => l.distanceCap i (l.constantSlope h)
  have p : mass (envelope c c.g) = ∫ z in body c, envelope c c.g z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z i
    exact le_antisymm (not_lt.mp fun q => i (fun _ j => (l.positiveIff.mp q _ j).le))
      (envPos _ _ _)
  rw [l.envelopeExact.1,setIntegral_congr_fun (bodyClosed _).measurableSet k,
    integral_const_mul] at p
  change optimum=c.g 0*innerVolume c at p
  rw [p,mul_comm (c.g 0),mul_assoc,l.constantWork h,mul_one]

#print axioms RimConvergence.constantSlope
#print axioms RimConvergence.constantWork
#print axioms RimConvergence.distanceVolume
end Rhombus
