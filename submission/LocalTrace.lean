import AdjointBound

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

theorem evalMassBound (i : Regular P) (j : Supported f) (p : ∀ x, (P x).positive)
    (t : ∀ x, traceF P x≤f x) (d : ∀ y, m.fee y≤C) (e : sizeSq v=1) (g : sizeSq b=1)
    (h : ℝ) : mass (fun x => (upgrade m P f (h • b) x).eval v)≤
    mass (fun x => (P x).eval v)+6*C*h^2*mass f := by
  obtain ⟨a,k⟩ := swapUpgrade i j m (h • b) v
  rw [k]
  unfold mass
  rw [←integral_const_mul,←integral_add (i.ev v).int (j.int.const_mul _)]
  exact integral_mono a.int ((i.ev v).int.add (j.int.const_mul _))
    fun x => adjointBound d e g h x (p x) (t x)

theorem Regular.trMass (i : Regular P) : mass (traceF P)=
    mass (fun x => (P x).eval ex)+mass (fun x => (P x).eval ey) := by
  rw [←massPlus (i.ev ex) (i.ev ey)]
  simp [Form.eval,ex,ey]
  rfl

theorem traceMassBound (i : Regular P) (j : Supported f) (p : ∀ x, (P x).positive)
    (t : ∀ x, traceF P x≤f x) (d : ∀ y, m.fee y≤C) (g : sizeSq b=1)
    (h : ℝ) : mass (traceF (upgrade m P f (h • b)))≤ mass (traceF P)+12*C*h^2*mass f := by
  rw [(i.up j _ _).trMass,i.trMass]
  have r := evalMassBound i j p t d (v:=ex) (by simp [sizeSq,ex]) g h
  have s := evalMassBound i j p t d (v:=ey) (by simp [sizeSq,ey]) g h
  linarith

theorem Bending.updateMass (i : Bending u P Q) (d : ∀ y, m.fee y≤C) (g : sizeSq b=1)
    (h : ℝ) : mass (totalT (upgrade m P (totalT P Q) (h • b))
      (upgrade m Q (totalT P Q) (h • b)))≤(1+24*C*h^2)*mass (totalT P Q) := by
  rw [(i.update _ _).totalMass]
  have t : ∀ y, traceF P y≤totalT P Q y := fun y => le_add_of_nonneg_right (i.sub y).tr
  linarith only [traceMassBound i.reg i.total i.pos t d g h,i.totalMass]

#print axioms evalMassBound
#print axioms Regular.trMass
#print axioms traceMassBound
#print axioms Bending.updateMass
end Rhombus
