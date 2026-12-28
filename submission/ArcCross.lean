import ArcTrace

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h : ℝ} {X Y g : ℝ → ℝ}

def variationAt (x h : ℝ) (X Y g : ℝ → ℝ) :=
  taxicab (residual x h X g) (residual x h Y g)

def rel (x h : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  reciprocal g t/arcMean (reciprocal g) x h

theorem ArcFrame.relMean (r : ArcFrame x h X Y g) :
    IntegrableOn (rel x h g) (arc x h) ∧ (∫ t in arc x h, rel x h g t)=h := by
  refine ⟨r.bi.div_const _,?_⟩
  unfold rel
  rw [integral_div,arcIntegral r.pos,mul_div_cancel_right₀ _ r.bp.ne']

theorem residualEq (x h : ℝ) (X g : ℝ → ℝ) (t : ℝ) :
    residual x h X g t=X t-rel x h g t*arcMean X x h := by
  rw [residual,rel,tilt]
  ring

theorem ArcFrame.crossBound (r : ArcFrame x h X Y g) (s t : ℝ)
    (p : 0<g t) (i : X s^2+Y s^2=1) :
    |Y t*X s-X t*Y s| ≤ variationAt x h X Y g t + rel x h g t*variationAt x h X Y g s := by
  have j : 0≤rel x h g t := div_nonneg (inv_nonneg.mpr p.le) r.bp.le
  have k := crossControl (a:=X t) (b:=Y t) (w:=rel x h g s)
    (m:=arcMean X x h) (n:=arcMean Y x h) i j
  have u : |arcMean X x h|≤1 := abs_le.mpr (by
    constructor <;> nlinarith [r.unitMean,sq_nonneg (arcMean Y x h)])
  have v : |arcMean Y x h|≤1 := abs_le.mpr (by
    constructor <;> nlinarith [r.unitMean,sq_nonneg (arcMean X x h)])
  simp only [variationAt,taxicab,residualEq]
  apply k.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ j
  rw [add_comm]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) v) (mul_le_of_le_one_left (abs_nonneg _) u)

#print axioms ArcFrame.relMean
#print axioms residualEq
#print axioms ArcFrame.crossBound
end Rhombus
