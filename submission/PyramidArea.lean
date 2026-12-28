import Pyramid

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem fiberLower (h : |x|+2*y≤2) (j : |x|+y≤39/25) (k : 3*|x|+y≤21/5) :
    2*y ≤ spanY basePoly x := by
  have e : Icc (-y) y ⊆ Prod.mk x ⁻¹' basePoly := by
    intro z i
    have b := abs_le.mpr i
    apply baseIff.mpr
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> linarith
  apply le_trans _ (measureReal_mono e (compactFiber baseCompact x).measure_lt_top.ne)
  rw [Real.volume_real_Icc]
  exact le_max_of_le_left (by linarith)

theorem spanLower (p : 0≤x) (h : x+2*y≤2) (j : x+y≤39/25) (k : 3*x+y≤21/5) :
    4*y ≤ pairedSpan basePoly 0 x := by
  have a := fiberLower (x:=x) (y:=y) (by rwa [abs_of_nonneg p]) (by rwa [abs_of_nonneg p])
    (by rwa [abs_of_nonneg p])
  have b := fiberLower (x:= -x) (y:=y) (by rwa [abs_neg,abs_of_nonneg p])
    (by rwa [abs_neg,abs_of_nonneg p]) (by rwa [abs_neg,abs_of_nonneg p])
  rw [pairedSpan,zero_add,zero_sub]
  linarith only [a,b]

theorem basePart {A B : ℝ} (i : a≤b)
    (k : ∀ x∈Icc a b, 4*(A-B*x)≤pairedSpan basePoly 0 x) :
    4*(A*(b-a)-B*(b^2-a^2)/2)≤∫ q in a..b, pairedSpan basePoly 0 q := by
  have p := continuous_id.intervalIntegrable a b (μ:=volume)
  have e := intervalIntegral.integral_mono_on i
    (((intervalIntegrable_const (c:=A)).sub (p.const_mul B)).const_mul 4)
    (pairedInt baseCompact 0 a b) k
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    intervalIntegrable_const (p.const_mul B),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at e
  simp only [id_eq,integral_id] at e
  linarith only [e]

theorem baseArea : (2:ℝ)*(210+195+700)/625 ≤ volume.real basePoly := by
  have e := pairedInt baseCompact 0
  rw [←pairedArea baseCompact (by norm_num) baseSpan,
    ←intervalIntegral.integral_add_adjacent_intervals (e 0 (33/25)) (e _ (35/25)),
    ←intervalIntegral.integral_add_adjacent_intervals (e 0 (28/25)) (e _ (33/25))]
  have u := basePart (A:=1) (B:=1/2) (show (0:ℝ)≤28/25 by norm_num)
    (fun x j => by apply spanLower <;> linarith [j.1,j.2])
  have v := basePart (A:=39/25) (B:=1) (show (28:ℝ)/25≤33/25 by norm_num)
    (fun x j => by apply spanLower <;> linarith [j.1,j.2])
  have w := basePart (A:=21/5) (B:=3) (show (33:ℝ)/25≤35/25 by norm_num)
    (fun x j => by apply spanLower <;> linarith [j.1,j.2])
  linarith only [u,v,w]

#print axioms fiberLower
#print axioms spanLower
#print axioms basePart
#print axioms baseArea
end Rhombus
