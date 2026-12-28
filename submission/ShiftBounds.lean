import MomentEstimates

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

theorem dirScale (f : Point → ℝ) (b : Point) (h : ℝ) :
    dir f (h • b)=fun x => h*dir f b x := by ext; simp [dir]

theorem Mask.difference (d : ∀ y, m.fee y≤C) (e : sizeSq v=1) (g : sizeSq b=1)
    (h : ℝ) (x : Point) :
    |moment (h • b) 1 (dir m.weight v) x-moment (-(h • b)) 1 (dir m.weight v) x|
      ≤ 2*C*|h| := by
  have k := m.good.dirField v
  have a (t : ℝ) : |moment (t • b) 2 (dir (dir m.weight v) (t • b)) x| ≤ 2*C*|t| := by
    apply momentBound (k.dirField _).diff.continuous
    intro y
    rw [dirScale,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (Mask.mixedBound d e g y) (abs_nonneg _)
  have r := a h
  have j := a (-h)
  rw [neg_smul,abs_neg] at j
  have i := momentStep k (h • b) x 1
  have n := momentStep k (-(h • b)) x 1
  norm_num at i n
  exact abs_le.mpr ⟨by linarith [(abs_le.mp r).1,(abs_le.mp j).2],
    by linarith [(abs_le.mp r).2,(abs_le.mp j).1]⟩

theorem Form.positive.crossUnit (p : A.positive) (e : sizeSq v=1) (g : sizeSq b=1) (h : ℝ) :
    |A.cross v (h • b)| ≤ |h| *A.tr := by
  rw [crossScale,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
  have j := p.crossBound v b
  rw [e,g] at j
  linarith

theorem Form.crossNeg (A : Form) (v w : Point) : A.cross v (-w)= -A.cross v w := by
  simp [cross]; ring

theorem Mask.crossCost (d : ∀ y, m.fee y≤C) (e : sizeSq v=1) (g : sizeSq b=1)
    (h : ℝ) (x : Point) (p : A.positive) :
    (moment (-(h • b)) 1 (dir m.weight v) x-moment (h • b) 1 (dir m.weight v) x)*
      A.cross v (h • b) ≤ 2*C*h^2*A.tr := by
  have c := (m.feePos x).trans (d x)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_sub_comm]
  exact (mul_le_mul (Mask.difference d e g h x) (p.crossUnit e g h) (abs_nonneg _)
    (by positivity)).trans_eq (by rw [show 2*C*|h| *(|h| * A.tr)=2*C*|h|^2*A.tr by ring,sq_abs])

#print axioms dirScale
#print axioms Mask.difference
#print axioms Form.positive.crossUnit
#print axioms Form.crossNeg
#print axioms Mask.crossCost
end Rhombus
