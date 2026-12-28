import SpliceSplit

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

theorem momentBound (i : Continuous f) (a : ∀ x, |f x|≤C) (j : ℕ) (w x : Point) :
    |moment w j f x|≤C := by
  have t : (∫ _ in Twice, C)=C := by simp [Twice]
  rw [moment]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ t.le
  apply setIntegral_mono_on (momentInt i w x j).abs
    (integrableOn_const (by simp [Twice])) measurableSet_Icc
  intro r h
  simp only [abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr h.2) (sub_le_self _ h.1))).trans (a _)

theorem sizeNeg (w : Point) : sizeSq (-w)=sizeSq w := by simp [sizeSq]
theorem sizeScale (h : ℝ) (v : Point) : sizeSq (h • v)=h^2*sizeSq v := by
  simp only [sizeSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring

theorem Mask.sweepClose (d : ∀ y, m.fee y≤C) (w x : Point) :
    |sweep w m.weight x-m.weight x| ≤ C*sizeSq w := by
  have r (v : Point) := momentBound (m.good.regular.ev v).cont
    (fun y => (m.secondBound y v).trans (mul_le_mul_of_nonneg_right (d y) (sizePos v))) 2 v x
  rw [m.good.sweepTaylor]
  have i := r (-w)
  rw [sizeNeg] at i
  have n := mul_nonneg ((m.feePos x).trans (d x)) (sizePos w)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp i).1,(abs_le.mp (r w)).1],
    by linarith [(abs_le.mp i).2,(abs_le.mp (r w)).2]⟩

theorem Form.crossScale (A : Form) (v b : Point) (h : ℝ) :
    A.cross v (h • b)=h*A.cross v b := by
  simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring

theorem Mask.mixedBound (d : ∀ y, m.fee y≤C) (e : sizeSq v=1) (g : sizeSq b=1)
    (x : Point) : |dir (dir m.weight v) b x|≤2*C := by
  have j (w : Point) := (m.secondBound x w).trans (mul_le_mul_of_nonneg_right (d x) (sizePos w))
  have r := abs_le.mp (j (v+b))
  have t := abs_le.mp (j (v-b))
  rw [←m.good.crossHess]
  simp only [Form.eval,Form.cross,sizeSq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at *
  have p := (m.feePos x).trans (d x)
  exact abs_le.mpr ⟨by linarith [congrArg (C*·) e,congrArg (C*·) g],
    by linarith [congrArg (C*·) e,congrArg (C*·) g]⟩

#print axioms momentBound
#print axioms sizeNeg
#print axioms sizeScale
#print axioms Mask.sweepClose
#print axioms Form.crossScale
#print axioms Mask.mixedBound
end Rhombus
