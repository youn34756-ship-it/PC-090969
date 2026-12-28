import DefectControl

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h : ℝ} {X Y g : ℝ → ℝ}

def swept (x : ℝ) (a : ℝ → ℝ) (t : ℝ) := ∫ s in Ioc x t, a s

def traced (x d : ℝ) (X Y : ℝ → ℝ) (o : Point) (t : ℝ) : Point :=
  (o.1-d*swept x Y t,o.2+d*swept x X t)

def offset (x d : ℝ) (X Y : ℝ → ℝ) (o : Point) (t : ℝ) :=
  pairing (X t) (Y t) o (traced x d X Y o t)

theorem sweepEstimate {a : ℝ → ℝ} (p : 0<h) (i : IntegrableOn a (arc x h)) {t : ℝ}
    (j : t ∈ arc x h) :
    |swept x a t|≤h*arcMean (fun u => |a u|) x h := by
  rw [←arcIntegral p]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_set i.abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall
      (Ioc_subset_Ioc le_rfl j.2)))

theorem ArcFrame.offsetFormula (r : ArcFrame x h X Y g) (o : Point) (d : ℝ)
    {t : ℝ} (j : t ∈ arc x h) :
    offset x d X Y o t = d * ∫ s in Ioc x t, Y t*X s-X t*Y s := by
  have z : Ioc x t ⊆ arc x h := Ioc_subset_Ioc le_rfl j.2
  rw [integral_sub ((r.xi.mono_set z).const_mul _) ((r.yi.mono_set z).const_mul _),
    integral_const_mul,integral_const_mul]
  simp only [offset,pairing,traced,swept]
  ring

theorem crossControl {a b c d v w m n : ℝ}
    (j : c^2+d^2=1) (l : 0≤v) :
    |b*c-a*d| ≤ (|a-v*m|+|b-v*n|)+v*(|m| * |d-w*n|+|n| * |c-w*m|) := by
  have k : b*c-a*d = (b-v*n)*c-(a-v*m)*d+v*(n*(c-w*m)-m*(d-w*n)) := by ring
  have u : |c|≤1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg d])
  have z : |d|≤1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg c])
  rw [k]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) z) (mul_le_of_le_one_right (abs_nonneg _) u)
  rw [abs_mul,abs_of_nonneg l]
  apply mul_le_mul_of_nonneg_left _ l
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,add_comm]

#print axioms sweepEstimate
#print axioms ArcFrame.offsetFormula
#print axioms crossControl
end Rhombus
