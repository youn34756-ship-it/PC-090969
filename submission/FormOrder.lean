import WeakBound

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

def Form.eval (A : Form) (v : Point) := A.xx*v.1^2+2*A.xy*v.1*v.2+A.yy*v.2^2

theorem SmoothField.evalHess (k : SmoothField ψ) (v x : Point) :
    (hess ψ x).eval v=dir (dir ψ v) v x := by
  have h := k.mixed ex ey x
  simp only [Form.eval,hess,k.second] at h ⊢
  have e : v=v.1 • ex+v.2 • ey := by ext <;> simp [ex,ey]
  conv_rhs => rw [e]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  rw [h]
  ring

theorem Form.eigen (A : Form) :
    ∃ v : Point, 0<v.1^2+v.2^2 ∧ A.eval v=A.hi*(v.1^2+v.2^2) := by
  by_cases e : A.hi=A.xx
  · refine ⟨ex,by norm_num [ex],by simp [ex,eval,e]⟩
  have p : 0<(A.hi-A.xx)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr e)
  refine ⟨(A.xy,A.hi-A.xx),add_pos_of_nonneg_of_pos (sq_nonneg _) p,?_⟩
  simp only [eval]
  linear_combination (A.xx-A.hi)*(A.roots A.hi)

theorem Form.energyBound (A : Form) (B : Point → ℝ)
    (p : ∀ v, 0≤B v) (d : ∀ v, A.eval v≤B v)
    (r : ∀ v : Point, B v+B (-v.2,v.1)=(B ex+B ey)*(v.1^2+v.2^2)) :
    A.nuclear≤2*(B ex+B ey)-A.tr := by
  rw [maxNorm]
  apply max_le
  · have x := d ex
    have y := d ey
    simp [eval,ex,ey] at x y
    unfold tr ex ey
    have h := p ex
    have j := p ey
    unfold ex at h
    unfold ey at j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨v,i,j⟩ := A.eigen
  have e : A.hi≤B ex+B ey := by
    apply le_of_mul_le_mul_right _ i
    rw [←j,←r]
    exact (d v).trans (le_add_of_nonneg_right (p _))
  unfold hi at e
  linarith

#print axioms SmoothField.evalHess
#print axioms Form.eigen
#print axioms Form.energyBound
end Rhombus
