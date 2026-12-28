import CutVolume

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def side (a b z : Point) := pairing (b.2-a.2) (a.1-b.1) a z
def length₁ (a b : Point) := |b.1-a.1|+|b.2-a.2|
def work (a b : Point) (w : ℝ) := ((b.1-a.1)^2+(b.2-a.2)^2)/w

/-- The directed segment has the plate on its left locally. The scale parameter
    w is segment length divided by the magnitude of the supporting slope. -/
inductive Chain (S : Set Point) (u : Point → ℝ) : Point → Point → ℝ → Prop
  | edge {a b : Point} {w : ℝ} (ha : a∈S) (hb : b∈S) (p : 0<w)
      (orient : ∀ z ∈ S, side a b z ≤ 0)
      (support : ∀ z, 0<u z → side a b z + w*u z ≤ 0) :
      Chain S u a b (work a b w)
  | join {a b c : Point} {D E : ℝ} (f : Chain S u a b D) (g : Chain S u b c E) :
      Chain S u a c (D+E)

variable {a b c : Point} {S : Set Point} {u v : Point → ℝ} {D : ℝ}

theorem Chain.less (f : Chain S u a b D) (h : ∀ z, v z ≤ u z) :
    Chain S v a b D := by
  induction f with
  | edge i j p t w =>
    apply Chain.edge i j p t
    intro z k
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h z) p.le)).trans
      (w z (k.trans_le (h z)))
  | join _ _ l r => exact l.join r

theorem Chain.endpoints (f : Chain S u a b D) : a ∈ S ∧ b ∈ S := by
  induction f with
  | edge i j _ _ _ => exact ⟨i,j⟩
  | join _ _ l r => exact ⟨l.1,r.2⟩

theorem length₁_nonneg (a b : Point) : 0≤length₁ a b := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem length₁_tri (a b c : Point) : length₁ a c ≤ length₁ a b + length₁ b c := by
  unfold length₁
  linarith [abs_sub_le c.1 b.1 a.1,abs_sub_le c.2 b.2 a.2]

theorem turnBound (a b c z : Point) :
    side a c z - side a b z - side b c z ≤ length₁ a b * length₁ b c := by
  have e : side a c z - side a b z - side b c z =
      (b.1-a.1)*(c.2-b.2)-(b.2-a.2)*(c.1-b.1) := by unfold side pairing;ring
  rw [e]
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  unfold length₁
  nlinarith [mul_nonneg (abs_nonneg (b.1-a.1)) (abs_nonneg (c.1-b.1)),
    mul_nonneg (abs_nonneg (b.2-a.2)) (abs_nonneg (c.2-b.2))]

#print axioms Chain.less
#print axioms Chain.endpoints
#print axioms length₁_nonneg
#print axioms length₁_tri
#print axioms turnBound
end Rhombus
