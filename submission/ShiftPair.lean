import SecondStep

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}

theorem SmoothField.smallShift (k : SmoothField ψ) (v : Point) {ε : ℝ} (a : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x t, |t|≤δ → |ψ (x+t • v)-ψ x|<ε := by
  obtain ⟨d,b,e⟩ := Metric.uniformContinuous_iff.mp
    (k.compact.uniformContinuous_of_continuous k.diff.continuous) ε a
  have p : 0<‖v‖+1 := by positivity
  refine ⟨d/(‖v‖+1),div_pos b p,fun x t i => ?_⟩
  rw [←Real.dist_eq]
  apply e
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right i (norm_nonneg _)).trans_lt
  exact (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos b p)).trans_eq
    (div_mul_cancel₀ d p.ne')

local instance : Measure.IsAddRightInvariant (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ)))

theorem shiftPair (u ψ : Point → ℝ) (v : Point) :
    (∫ x, u x*ψ (x+v))=∫ x, u (x+-v)*ψ x := by
  rw [←integral_add_right_eq_self (fun x => u x*ψ (x+v)) (-v)]
  simp

theorem SmoothField.productInt (k : SmoothField ψ) (i : Continuous u) (v : Point) :
    Integrable (fun x => u (x+v)*ψ x) :=
  ((i.comp (continuous_id.add continuous_const)).mul k.diff.continuous).integrable_of_hasCompactSupport
    k.compact.mul_left

theorem SmoothField.shiftInt (k : SmoothField ψ) (i : Continuous u) (v : Point) :
    Integrable (fun x => u x*ψ (x+v)) := by
  simpa using (k.productInt i (-v)).comp_add_right v

theorem SmoothField.exchangeStep (k : SmoothField ψ) (i : Continuous u) (v : Point) (h : ℝ) :
    Integrable (fun x => u x*stepTwo ψ v h x) ∧
    Integrable (fun x => stepTwo u v h x*ψ x) ∧
    (∫ x, u x*stepTwo ψ v h x)=(∫ x, stepTwo u v h x*ψ x) := by
  have r : Integrable (fun x => u x*ψ x) := by simpa using k.productInt i 0
  have e : (fun x => u x*stepTwo ψ v h x)=
      fun x => (u x*ψ (x+h • v)+u x*ψ (x+(-h) • v))-2*(u x*ψ x) := by
    ext; unfold stepTwo;ring
  have f : (fun x => stepTwo u v h x*ψ x)=
      fun x => (u (x+(-h) • v)*ψ x+u (x+h • v)*ψ x)-2*(u x*ψ x) := by
    ext; unfold stepTwo;ring
  rw [e,f]
  have a := k.shiftInt i (h • v)
  have b := k.shiftInt i ((-h) • v)
  have m := k.productInt i ((-h) • v)
  have n := k.productInt i (h • v)
  refine ⟨(a.add b).sub (r.const_mul 2),(m.add n).sub (r.const_mul 2),?_⟩
  rw [integral_sub (a.add b |>.congr (g:=fun x => u x*ψ (x+h • v)+u x*ψ (x+(-h) • v)) (EventuallyEq.rfl)) (r.const_mul 2),integral_sub (m.add n |>.congr (g:=fun x => u (x+(-h) • v)*ψ x+u (x+h • v)*ψ x) (EventuallyEq.rfl)) (r.const_mul 2),
    integral_add a b,integral_add m n,shiftPair u ψ (h • v),shiftPair u ψ ((-h) • v)]
  simp only [neg_smul,neg_neg]

#print axioms SmoothField.smallShift
#print axioms shiftPair
#print axioms SmoothField.productInt
#print axioms SmoothField.shiftInt
#print axioms SmoothField.exchangeStep
end Rhombus
