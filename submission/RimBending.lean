import Bending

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


theorem Regular.minus (p : Regular P) (q : Regular Q) :
    Regular (fun x => (P x).minus (Q x)) := by
  intro v
  simp only [Form.minusEval]
  exact ⟨(p v).1.sub (q v).1,(p v).2.sub (q v).2⟩

theorem RimConvergence.pairRegular (l : RimConvergence R φ c)
    (k : SmoothField ψ) (v : Point) :
    Continuous (fun x => boundaryPair c v (reflected ψ x)) ∧
    HasCompactSupport (fun x => boundaryPair c v (reflected ψ x)) := by
  have d : Continuous (fun x => ∫ s in Once, density c v (reflected ψ x ∘ c.z) s) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact ((continuous_const.mul (l.gCont.comp continuous_snd)).mul
      (((l.dotCont v).comp continuous_snd).pow 2)).mul
        (k.diff.continuous.comp (continuous_fst.sub (l.cont.comp continuous_snd)))
  constructor
  · simp only [boundaryPair,Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact d
  let T := (fun p : Point × ℝ => p.1+c.z p.2) '' (tsupport ψ ×ˢ Once)
  have i : IsCompact T := (IsCompact.prod k.compact isCompact_Icc).image
    (continuous_fst.add (l.cont.comp continuous_snd))
  apply HasCompactSupport.of_support_subset_isCompact i
  intro x h
  by_contra n
  apply h
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s j
  have e : ψ (x-c.z s)=0 := image_eq_zero_of_notMem_tsupport (fun m => n
    ⟨(x-c.z s,s),⟨m,Ico_subset_Icc_self j⟩,sub_add_cancel _ _⟩)
  simp [density,reflected,e]

theorem RimConvergence.bending (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) : Bending (blur (envelope c c.g) ψ)
    (Form.boundaryPart c ψ) (Form.innerPart c ψ) := by
  have i : Regular (Form.boundaryPart c ψ) := by
    intro v
    simp only [Form.boundaryPart,l.boundaryEval (k.reflectField _).diff.continuous]
    exact l.pairRegular k v
  exact ⟨l.cap.blurField k,i,i.minus (l.cap.blurField k).regular,
    fun x => (l.splitHess k p x).1,fun x => (l.splitHess k p x).2.1,
    fun x => (l.splitHess k p x).2.2⟩

#print axioms Regular.minus
#print axioms RimConvergence.pairRegular
#print axioms RimConvergence.bending
end Rhombus
