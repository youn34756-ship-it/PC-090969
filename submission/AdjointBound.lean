import AdjointBand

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

def adjUpdate (m : Mask) (P : Point → Form) (f : Point → ℝ) (w x v : Point) :=
  (1-m.weight x)*(P x).eval v+(adjValue m P f w x v+adjValue m P f (-w) x v)/2

theorem swapUpgrade (i : Regular P) (j : Supported f) (m : Mask) (w v : Point) :
    Supported (fun x => adjUpdate m P f w x v) ∧
    mass (fun x => (upgrade m P f w x).eval v)=mass (fun x => adjUpdate m P f w x v) := by
  have k := (i.ev v).mul (u:=fun x => 1-m.weight x) (continuous_const.sub m.good.diff.continuous)
  have a (b) := i.bandCC j m b v
  have d (b) := i.adjCC j m b v
  refine ⟨k.add (((d w).add (d (-w))).half),?_⟩
  simp only [upgradeEval i,updateValue,adjUpdate]
  rw [massPlus k (((a w).add (a (-w))).half),massPlus k (((d w).add (d (-w))).half),
    massAvg (a w) (a (-w)),massAvg (d w) (d (-w)),bandSwap i j,bandSwap i j]

theorem Mask.feeLine (d : ∀ y, m.fee y≤C) (w x : Point) : along w m.fee x≤C := by
  have e := momentBound m.feeCont (fun y => (abs_of_nonneg (m.feePos y)).trans_le (d y)) 0 w x
  rw [momentZero] at e
  exact (le_abs_self _).trans e

theorem Mask.hessCost (d : ∀ y, m.fee y≤C) (e : sizeSq v=1)
    (w x : Point) (p : A.positive) :
    A.eval w*moment (-w) 2 (fun y => (hess m.weight y).eval v) x≤C*sizeSq w*A.tr := by
  have n := (m.feePos x).trans (d x)
  have k := momentBound (m.good.regular.ev v).cont
    (fun y => (m.secondBound y v).trans (mul_le_mul_of_nonneg_right (d y) (sizePos v))) 2 (-w) x
  rw [e,mul_one] at k
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans k) (p w)).trans
  exact (mul_le_mul_of_nonneg_right (p.upper w) n).trans_eq (by ring)

theorem adjointBound (d : ∀ y, m.fee y≤C) (e : sizeSq v=1) (g : sizeSq b=1)
    (h : ℝ) (x : Point) (p : (P x).positive) (t : (P x).tr ≤ f x) :
    adjUpdate m P f (h • b) x v≤(P x).eval v+6*C*h^2*f x := by
  let w := h • b
  have r : sizeSq w=h^2 := by simp [w,sizeScale,g]
  have n := (m.feePos x).trans (d x)
  have a := Mask.crossCost d e g h x p
  have i := Mask.hessCost d e w x p
  have j := Mask.hessCost d e (-w) x p
  have l := (abs_le.mp (Mask.sweepClose d w x)).2
  have k := p.upper v
  rw [e,mul_one] at k
  have q := mul_le_mul l (k.trans t) (p v) (mul_nonneg n (sizePos w))
  have z (y : Point) := mul_le_mul_of_nonneg_left (Mask.feeLine d y x)
    (mul_nonneg (sq_nonneg h) (p.tr.trans t))
  have y := mul_le_mul_of_nonneg_left t (mul_nonneg n (sq_nonneg h))
  change adjUpdate m P f w x v≤_
  change (moment (-w) 1 (dir m.weight v) x-moment w 1 (dir m.weight v) x)*
    (P x).cross v w ≤ _ at a
  simp only [adjUpdate,adjValue,Form.crossNeg,sweep,neg_neg,sizeNeg,r,e] at i j q ⊢
  linarith only [a,i,j,q,z w,z (-w),y,mul_nonneg (mul_nonneg n (sq_nonneg h)) (p.tr.trans t)]

#print axioms swapUpgrade
#print axioms Mask.feeLine
#print axioms Mask.hessCost
#print axioms adjointBound
end Rhombus
