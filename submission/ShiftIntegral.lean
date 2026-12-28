import PaidTrace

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


theorem Supported.joint (i : Supported u) (w : Point) (j : ℕ) :
    Integrable (fun p : ℝ × Point => (1-p.1)^j*u (p.2+p.1 • w))
      ((volume.restrict Twice).prod volume) := by
  refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by
    have := i.cont;fun_prop))).mpr ⟨Eventually.of_forall fun t =>
      (i.int.comp_add_right (t • w)).const_mul ((1-t)^j),?_⟩
  simp only [norm_mul,integral_const_mul,integral_add_right_eq_self (fun x => ‖u x‖)]
  exact (show Continuous (fun t : ℝ => ‖(1-t)^j‖*(∫ x, ‖u x‖)) by
    fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem Supported.massLine (i : Supported u) (w : Point) : mass (along w u)=mass u := by
  have e := i.joint w 0
  simp only [pow_zero,one_mul] at e
  unfold mass along
  rw [←integral_integral_swap (f:=fun t x => u (x+t • w)) e]
  simp [integral_add_right_eq_self, Twice]

theorem Supported.massMean (i : Supported u) (w : Point) : mass (sweep w u)=mass u := by
  have a := i.massLine w
  have b := i.massLine (-w)
  unfold mass at *
  unfold sweep
  rw [integral_div,integral_add (i.line _).int (i.line _).int,a,b]
  ring

theorem Supported.jointMul (i : Supported u) (d : Supported f) (w : Point) (j : ℕ) :
    Integrable (fun p : ℝ × Point => f p.2*((1-p.1)^j*u (p.2+p.1 • w)))
      ((volume.restrict Twice).prod volume) := by
  obtain ⟨D,_,a⟩ := d.bound
  exact (i.joint w j).bdd_mul (d.cont.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa using a p.2)

theorem Supported.transfer (i : Supported u) (d : Supported f) (w : Point) (j : ℕ) :
    (∫ x, f x*moment w j u x)=(∫ x, u x*moment (-w) j f x) := by
  simp only [moment,←integral_const_mul]
  rw [←integral_integral_swap (f:=fun t x => f x*((1-t)^j*u (x+t • w))) (i.jointMul d w j),
    ←integral_integral_swap (f:=fun t x => u x*((1-t)^j*f (x+t • -w))) (d.jointMul i (-w) j)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [←integral_add_right_eq_self (fun x => u x*((1-t)^j*f (x+t • -w))) (t • w)]
  simp [smul_neg,mul_comm,mul_left_comm]

theorem Supported.shiftMean (i : Supported u) (d : Supported f) (w : Point) :
    (∫ x, f x*sweep w u x)=(∫ x, u x*sweep w f x) := by
  have a (v : Point) := i.transfer d v 0
  simp only [momentZero] at a
  simp only [sweep,←mul_div_assoc,mul_add,integral_div]
  rw [integral_add ((i.line _).mul d.cont).int ((i.line _).mul d.cont).int,
    integral_add ((d.line _).mul i.cont).int ((d.line _).mul i.cont).int,a w,a (-w),neg_neg,add_comm]

#print axioms Supported.joint
#print axioms Supported.massLine
#print axioms Supported.massMean
#print axioms Supported.jointMul
#print axioms Supported.transfer
#print axioms Supported.shiftMean
end Rhombus
