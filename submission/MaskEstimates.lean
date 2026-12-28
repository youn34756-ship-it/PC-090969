import LocalMask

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

theorem dirComponents (u : Point → ℝ) (v x : Point) :
    dir u v x=v.1*dir u ex x+v.2*dir u ey x := by
  have e : v=v.1 • ex+v.2 • ey := by ext <;> simp [ex,ey]
  unfold dir
  conv_lhs => rw [e]
  simp

theorem Mask.firstBound (m : Mask) (x v : Point) :
    4*(dir m.root v x)^2≤m.fee x*sizeSq v := by
  rw [dirComponents m.root v]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show
    4*(dir m.root ex x ^ 2+dir m.root ey x ^ 2)≤m.fee x from
    le_add_of_nonneg_right (by positivity)) (sizePos v))
  unfold sizeSq
  linarith only [sq_nonneg (v.1*dir m.root ey x-v.2*dir m.root ex x)]

theorem dirHere {a : ℝ} (i : ∀ᶠ y in 𝓝 x, u y=a) (v : Point) : dir u v x=0 := by
  have e : u=ᶠ[𝓝 x] fun _ => a := i
  rw [dir,e.fderiv_eq,fderiv_const_apply]
  rfl

theorem hessHere {a : ℝ} (i : ∀ᶠ y in 𝓝 x, u y=a) (v w : Point) : dir (dir u v) w x=0 :=
  dirHere (i.eventually_nhds.mono fun _ j => dirHere j v) w

theorem Mask.flat {a : ℝ} (i : ∀ᶠ y in 𝓝 x, m.root y=a) :
    m.weight x=a^2 ∧ (∀ v, dir m.weight v x=0) ∧
    (∀ v, (hess m.weight x).eval v=0) ∧ m.fee x=0 := by
  have h : ∀ᶠ y in 𝓝 x, m.weight y=a*a := i.mono fun y j => by rw [weight,j]
  exact ⟨by rw [h.self_of_nhds,sq],dirHere h,fun v => by rw [m.good.evalHess,hessHere h],
    by simp [fee,hess,dirHere i,hessHere h]⟩

theorem Mask.penalty (m : Mask) (x v w : Point) (p : A.positive) (i : t∈Twice)
    {D : ℝ} (d : A.tr≤D) :
    0 ≤ m.weight x*A.eval v+2*(1-t)*dir m.weight v x*A.cross v w+
      (1-t)^2*((hess m.weight x).eval v/2)*A.eval w+
      (2*m.fee x*sizeSq v*sizeSq w)*D := by
  have n := sizePos v
  have j := m.feePos x
  have a := p w
  have b : (1-t)^2≤1 := by nlinarith [i.1,i.2]
  have e := p.complete (m.root x) (2*(1-t)*dir m.root v x) v w
  have g := mul_le_mul_of_nonneg_right
    (show (2*(1-t)*dir m.root v x)^2≤m.fee x*sizeSq v by
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (dir m.root v x)),m.firstBound x v]) a
  have r := mul_le_mul_of_nonneg_right (abs_le.mp (m.secondBound x v)).1
    (mul_nonneg (sq_nonneg (1-t)) a)
  have q := mul_le_mul_of_nonneg_right b (mul_nonneg (mul_nonneg j n) a)
  have y := mul_le_mul_of_nonneg_left ((p.upper w).trans
    (mul_le_mul_of_nonneg_right d (sizePos w))) (mul_nonneg j n)
  rw [dWeight,weight]
  linarith only [e,g,r,q,y,mul_nonneg (mul_nonneg j n) a]

#print axioms dirComponents
#print axioms Mask.firstBound
#print axioms dirHere
#print axioms hessHere
#print axioms Mask.flat
#print axioms Mask.penalty
end Rhombus
