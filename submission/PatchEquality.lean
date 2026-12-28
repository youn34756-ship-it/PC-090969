import DoubleSplice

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

def coreMask (m : Mask) (h : ℝ) (x : Point) :=
  ∀ y, dist y x≤h → ∀ᶠ z in 𝓝 y, m.root z=1

theorem shiftDist (e : sizeSq v=1) (a : 0≤h) (i : t∈Twice) (x : Point) :
    dist (x+t • (h • v)) x≤h := by
  have d := maxSize v
  rw [e] at d
  have n : ‖v‖≤1 := by nlinarith
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg i.1,abs_of_nonneg a]
  exact (mul_le_of_le_one_left (by positivity) i.2).trans (mul_le_of_le_one_right a n)

theorem sweepCongr (e : sizeSq v=1) (a : 0≤h)
    (k : ∀ y, dist y x≤h → f y=u y) :
    sweep (h • v) f x=sweep (h • v) u x := by
  have r (w : Point) (j : sizeSq w=1) :
      along (h • w) f x=along (h • w) u x :=
    setIntegral_congr_fun measurableSet_Icc fun _ i => k _ (shiftDist j a i x)
  rw [sweep,sweep,←smul_neg,r _ e,r (-v) (by rw [sizeNeg,e])]

theorem patchEval (i : Regular P) (j : Regular Q) (a : 0≤h) (e : coreMask m h x) (v : Point) :
    (patchP m h P Q x).eval v=squareAvg h (fun y => (P y).eval v) x ∧
    (patchQ m h P Q x).eval v=squareAvg h (fun y => (Q y).eval v) x := by
  have r := e x (by simpa)
  have t : Supported (totalT P Q) := i.tr.add j.tr
  constructor
  · rw [patchP,nextP,nextP,updateFlat r (i.up t m _)]
    apply sweepCongr sizeY a
    exact fun y d => updateFlat (e y d) i _ _ _
  rw [patchQ,nextQ,nextQ,updateFlat r (j.up t m _)]
  apply sweepCongr sizeY a
  exact fun y d => updateFlat (e y d) j _ _ _

theorem assembleSelf (A : Form) : assemble A.eval=A :=
  Form.eq_eval fun v => (assembleEval _ _).trans (A.threeEval v)

theorem patchEq (i : Regular P) (j : Regular Q) (a : 0≤h) (e : coreMask m h x) :
    patchP m h P Q x=squareF P h x ∧ patchQ m h P Q x=squareF Q h x := by
  have p := patchEval i j a e
  constructor
  · simp only [squareF,←(fun v => (p v).1)]
    exact (assembleSelf _).symm
  simp only [squareF,←(fun v => (p v).2)]
  exact (assembleSelf _).symm

#print axioms shiftDist
#print axioms sweepCongr
#print axioms patchEval
#print axioms assembleSelf
#print axioms patchEq
end Rhombus
