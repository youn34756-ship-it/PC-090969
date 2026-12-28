import PatchEquality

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

abbrev Outer (c : Curve) (ψ : Point → ℝ) := Form.boundaryPart c ψ
abbrev Inner (c : Curve) (ψ : Point → ℝ) := Form.innerPart c ψ
def waste (m : Mask) (h : ℝ) (c : Curve) (ψ : Point → ℝ) :=
  remainder (patchP m h (Outer c ψ) (Inner c ψ)) (patchQ m h (Outer c ψ) (Inner c ψ))

theorem blurPositive (p : ∀ x, 0≤ψ x) (q : ∀ x, 0≤u x) (x : Point) :
    0≤blur u ψ x := integral_nonneg fun y => mul_nonneg (q y) (p _)

theorem feeArithmetic {a b d z : ℝ} (hc : 0<C) (p : 0≤h) (r : h≤1)
    (s : C*h^2≤1) (n : 0≤b) (m : 0≤z)
    (i : (1+2*h^2)^2*(5*b)≤(1+2*h^2)^2*(5*a)-d)
    (j : a≤(1+24*C*h^2)^2*(2*z)) (k : (1-C*h^2)^2*(10*z)≤d) :
    b≤(16+11236*C)*h^2*z := by
  have t : (1+2*h^2)^2*(1+24*C*h^2)^2≤1+8*h^2+5616*C*h^2 := by
    have x : (1+2*h^2)^2≤1+8*h^2 := by
      linarith [mul_le_mul_of_nonneg_right (show h^2≤1 by nlinarith) (sq_nonneg h)]
    have y : (1+24*C*h^2)^2≤1+624*C*h^2 := by
      linarith only [mul_le_mul_of_nonneg_right s (show 0≤C*h^2 by positivity)]
    have a1 : (1+2*h^2)^2≤9 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (1+2*h^2)),x,
      mul_le_mul_of_nonneg_right a1 (show 0≤C*h^2 by positivity)]
  have u : 1≤(1+2*h^2)^2 := by nlinarith
  linarith only [i,mul_le_mul_of_nonneg_left j (sq_nonneg (1+2*h^2)),k,
    mul_le_mul_of_nonneg_right t m,mul_le_mul_of_nonneg_right u n,
    mul_nonneg (sq_nonneg (C*h^2)) m]

theorem RimConvergence.localSlack (l : RimConvergence R φ c) (eq : pressure*optimum=10)
    (k : SmoothField ψ) (q : ∀ x, 0≤ψ x) (p : 0<h) (r : h≤1) (f : fitsScale ψ (h^2))
    (d : ∀ y, m.fee y≤C) (hc : 0<C) (s : C*h^2≤1) :
    Integrable (waste m h c ψ) ∧ (∀ x, 0≤waste m h c ψ x) ∧
    mass (waste m h c ψ)≤(16+11236*C)*h^2*mass ψ := by
  have i := l.bending k q
  have a := i.patchField m h
  have j := a.leftover
  have b := a.budget (by positivity) (patchSupport m h (by nlinarith)
    (l.cap.blurSupport (sq_pos_of_pos p) f))
  have y := i.patchUpper d h
  rw [l.initialCost k q] at y
  have z := mul_le_mul_of_nonneg_left (i.patchLower (blurPositive q (envPos _ _)) d s)
    pressureNonneg
  rw [l.cap.blurMass k,l.envelopeExact.1] at z
  have o : 0≤mass (waste m h c ψ) := integral_nonneg (fun x => j.2.1 x)
  refine ⟨j.1,j.2.1,feeArithmetic hc p.le r s o (integral_nonneg (fun x => q x)) b y ?_⟩
  linarith only [z,congrArg (fun x => x*((1-C*h^2)^2*mass ψ)) eq]

#print axioms blurPositive
#print axioms feeArithmetic
#print axioms RimConvergence.localSlack
end Rhombus
