import HessianIntegral

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open scoped ContDiff
variable {u : Point → ℝ} {x y z : Point} {a b d t : ℝ}


theorem energyNonneg (u : Point → ℝ) : 0≤energy u :=
  integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem testExists : ∃ u, TestVelocity u := by
  have h : omega∈𝓝 (0:Point) := openPlate.mem_nhds (by norm_num [omega])
  obtain ⟨u,i,j,k,m,e⟩ := exists_contDiff_tsupport_subset (n:=⊤) h
  refine ⟨u,⟨k,j⟩,i,?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero k.continuous
    (k.continuous.integrable_of_hasCompactSupport j)
    (fun x => (m (mem_range_self x)).1) (e.trans_ne one_ne_zero)

theorem ratioPositive (i : t∈smoothRatios) : 0≤t := by
  obtain ⟨u,k,rfl⟩ := i
  exact div_nonneg (mul_nonneg (by norm_num) (energyNonneg _)) k.volume.le

theorem pressureNonneg : 0≤pressure := by
  obtain ⟨u,k⟩ := testExists
  exact le_csInf (show smoothRatios.Nonempty from ⟨_,u,k,rfl⟩) (fun _ i => ratioPositive i)

theorem TestVelocity.compare (k : TestVelocity u) : pressure*mass u≤5*energy u := by
  apply (le_div_iff₀ k.volume).mp
  exact csInf_le ⟨0,fun _ i => ratioPositive i⟩ ⟨u,k,rfl⟩

theorem smoothLower (h : ∀ u, TestVelocity u → a*mass u≤5*energy u) :
    a≤pressure := by
  obtain ⟨u,k⟩ := testExists
  apply le_csInf (show smoothRatios.Nonempty from ⟨_,u,k,rfl⟩)
  rintro _ ⟨v,f,rfl⟩
  exact (le_div_iff₀ f.volume).mpr (h v f)

def compress (u : Point → ℝ) (a : ℝ) (x : Point) := u (a • x)

theorem massCompress (h : 0<a) (u : Point → ℝ) :
    mass (compress u a)=(a^2)⁻¹*mass u := by
  let inst : Measure.IsAddHaarMeasure (volume : Measure Point) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  unfold mass compress
  rw [Measure.integral_comp_smul_of_nonneg _ u a (hR:=h.le),Module.finrank_prod,
    Module.finrank_self,smul_eq_mul]

theorem SmoothField.compressField (k : SmoothField u) (h : 0<a) : SmoothField (compress u a) :=
  ⟨k.diff.comp (show ContDiff ℝ ∞ (fun x : Point => a • x) by fun_prop),k.compact.comp_smul h.ne'⟩

theorem SmoothField.compressGrad (k : SmoothField u) (a : ℝ) (v : Point) :
    dir (compress u a) v=fun z => a*dir u v (a • z) := by
  funext z
  have h := (k.gradient (a • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul a)
  have e := congrArg (fun g : Point →L[ℝ] ℝ => g v) h.fderiv
  simp at e
  exact e

#print axioms energyNonneg
#print axioms testExists
#print axioms ratioPositive
#print axioms pressureNonneg
#print axioms TestVelocity.compare
#print axioms smoothLower
#print axioms massCompress
#print axioms SmoothField.compressField
#print axioms SmoothField.compressGrad
end Rhombus
