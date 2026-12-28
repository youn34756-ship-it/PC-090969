import PressureUpper

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

def Form.positive (A : Form) := ∀ v, 0≤A.eval v
def Form.mix (A B : Form) := A.xx*B.xx+2*A.xy*B.xy+A.yy*B.yy
def Form.minus (A B : Form) : Form := ⟨A.xx-B.xx,A.xy-B.xy,A.yy-B.yy⟩

variable {A B : Form}

theorem Form.positive.xx (p : A.positive) : 0≤A.xx := by
  simpa [eval,ex] using p ex

theorem Form.positive.yy (p : A.positive) : 0≤A.yy := by
  simpa [eval,ey] using p ey

theorem Form.positive.tr (p : A.positive) : 0≤A.tr := add_nonneg p.xx p.yy

theorem Form.positive.det (p : A.positive) : A.xy^2≤A.xx*A.yy := by
  by_cases e : A.xx=0
  · have h := p (-(A.yy+1)*A.xy,A.xy^2)
    simp only [eval,e] at h
    rw [e,zero_mul]
    by_contra! j
    have u := mul_pos (show 0<A.yy+2 by linarith [p.yy]) (mul_pos j j)
    linarith
  have h := p (-A.xy,A.xx)
  simp only [eval] at h
  apply le_of_mul_le_mul_left _ (p.xx.lt_of_ne (Ne.symm e))
  linarith

theorem Form.positive.mix (p : A.positive) (q : B.positive) : 0≤A.mix B := by
  by_cases e : A.xx=0
  · have u : A.xy=0 := by
      have r := p.det
      rw [e,zero_mul] at r
      nlinarith
    simp [Form.mix,e,u,mul_nonneg p.yy q.yy]
  have h := q (A.xx,A.xy)
  have n := mul_le_mul_of_nonneg_right p.det q.yy
  simp only [eval] at h
  unfold Form.mix
  apply le_of_mul_le_mul_left _ (p.xx.lt_of_ne (Ne.symm e))
  linarith

theorem Form.positive.mixLe (p : A.positive) (q : B.positive) :
    A.mix B≤A.tr*B.tr := by
  let C : Form := ⟨B.yy,-B.xy,B.xx⟩
  have r : C.positive := by
    intro v
    have h := q (-v.2,v.1)
    simp only [eval,C] at h ⊢
    linarith
  have h := p.mix r
  simp only [Form.mix,C,Form.tr] at h ⊢
  linarith

#print axioms Form.positive.xx
#print axioms Form.positive.yy
#print axioms Form.positive.tr
#print axioms Form.positive.det
#print axioms Form.positive.mix
#print axioms Form.positive.mixLe
end Rhombus
