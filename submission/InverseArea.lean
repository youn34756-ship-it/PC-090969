import TubeImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}
variable {K : NNReal} {δ : ℝ}
variable {S : Set Point} {G : Point → Point} {a b₀ r : ℝ}

theorem planeArea (j : LipschitzOnWith K G S) :
    volume (G '' S)≤((K^2:NNReal) : ENNReal)*volume S := by
  let μ := (Measure.hausdorffMeasure (Module.finrank ℝ Point) : Measure Point)
  have e := Measure.isAddLeftInvariant_eq_smul (volume : Measure Point) μ
  have h : μ (G '' S) ≤ ((K^2:NNReal) : ENNReal)*μ S := by
    have r := j.hausdorffMeasure_image_le (d:=(Module.finrank ℝ Point : ℝ)) (by positivity)
    unfold μ
    simpa only [Module.finrank_prod,Module.finrank_self,ENNReal.rpow_natCast,
      ENNReal.coe_pow,show (1:ℕ)+1=2 by rfl] using r
  rw [e,Measure.smul_apply,Measure.smul_apply,ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,
    smul_eq_mul,mul_left_comm ((K^2:NNReal) : ENNReal)]
  exact mul_le_mul_right h _

theorem inverseMeasure (p : Continuous G)
    (d : ∀ x∈S, ∀ y∈S, dist x y≤K*dist (G x) (G y)) :
    Measure.map G (volume.restrict S) ≤ (K^2:NNReal) • volume := by
  refine Measure.le_iff.mpr fun T k => ?_
  rw [Measure.map_apply p.measurable k,Measure.restrict_apply (p.measurable k),Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul]
  let U := G ⁻¹' T ∩ S
  have e : InjOn G U := by
    intro x i y j h
    have n := d x i.2 y j.2
    rw [h,dist_self,mul_zero] at n
    exact dist_le_zero.mp n
  have b := e.leftInvOn_invFunOn
  have v : LipschitzOnWith K (Function.invFunOn G U) (G '' U) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩
    rw [b i,b j]
    exact d _ i.2 _ j.2
  refine (measure_mono ?_).trans ((planeArea v).trans ?_)
  · exact fun x i => ⟨G x,mem_image_of_mem _ i,b i⟩
  exact mul_le_mul' le_rfl (measure_mono (image_subset_iff.mpr inter_subset_left))

theorem inverseIntegral (p : Continuous G)
    (d : ∀ x∈S, ∀ y∈S, dist x y≤K*dist (G x) (G y))
    (i : Integrable u) (q : ∀ x, 0≤u x) :
    (∫ x in S, u (G x))≤(K:ℝ)^2*mass u := by
  have m := inverseMeasure p d
  have a : Integrable u ((K^2:NNReal) • volume) := i.smul_measure_nnreal
  have j := integral_mono_measure m (Eventually.of_forall fun x => q x) a
  rw [integral_map p.measurable.aemeasurable (a.mono_measure m).aestronglyMeasurable,
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_pow,smul_eq_mul] at j
  exact j

#print axioms planeArea
#print axioms inverseMeasure
#print axioms inverseIntegral
end Rhombus
