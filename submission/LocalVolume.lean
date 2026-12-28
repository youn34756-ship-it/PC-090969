import LocalTrace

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

theorem splicePos (m : Mask) (w : Point) (p : ∀ x, 0≤u x) (x : Point) :
    0≤splice m w u x := by
  simp only [splice,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  linarith only [mul_nonneg (sub_nonneg.mpr (m.bounds x).2) (p x),
    mul_nonneg (m.bounds x).1 (sweepNonneg p w x)]

theorem spliceMass (i : SmoothField u) (m : Mask) (w : Point) :
    mass (splice m w u)=mass (fun x => (1+(sweep w m.weight x-m.weight x))*u x) := by
  have k := m.good.cc
  have z := i.cc
  have a := z.mean w
  have j := k.mean w
  have e (x : Point) : splice m w u x=u x+(m.weight x*sweep w u x-m.weight x*u x) := by
    simp [splice,mul_sub]
  have t (x : Point) : (1+(sweep w m.weight x-m.weight x))*u x=
      u x+(u x*sweep w m.weight x-m.weight x*u x) := by ring
  unfold mass
  simp only [e,t]
  have d := z.mul k.cont
  have n := a.mul k.cont
  have r := j.mul z.cont
  rw [integral_add i.int (n.sub d).int,integral_add i.int (r.sub d).int,integral_sub n.int d.int,
    integral_sub r.int d.int,z.shiftMean k]

theorem spliceLower (i : SmoothField u) (p : ∀ x, 0≤u x) (d : ∀ y, m.fee y≤C)
    (g : sizeSq b=1) (h : ℝ) :
    (1-C*h^2)*mass u ≤ mass (splice m (h • b) u) := by
  rw [spliceMass i]
  have j := m.good.cc
  have r := (j.mean (h • b)).cont
  have c := j.cont
  unfold mass
  rw [←integral_const_mul]
  apply integral_mono (i.int.const_mul _) (i.cc.mul (u:=fun x =>
    1+(sweep (h • b) m.weight x-m.weight x)) (by fun_prop)).int
  intro x
  apply mul_le_mul_of_nonneg_right _ (p x)
  have t := (abs_le.mp (Mask.sweepClose d (h • b) x)).1
  rw [sizeScale,g] at t
  linarith

theorem bandFlat (i : ∀ᶠ y in 𝓝 x, m.root y=1) (P : Point → Form)
    (f : Point → ℝ) (v w : Point) :
    (bandValue m P f w x v)=along w (fun y => (P y).eval v) x := by
  obtain ⟨a,b,d,e⟩ := Mask.flat i
  simp [bandValue,a,b,d,e]

theorem updateFlat (i : ∀ᶠ y in 𝓝 x, m.root y=1) (p : Regular P)
    (f : Point → ℝ) (v w : Point) :
    (upgrade m P f w x).eval v=sweep w (fun y => (P y).eval v) x := by
  simp [upgradeEval p,updateValue,sweep,bandFlat i,(Mask.flat i).1]

#print axioms splicePos
#print axioms spliceMass
#print axioms spliceLower
#print axioms bandFlat
#print axioms updateFlat
end Rhombus
