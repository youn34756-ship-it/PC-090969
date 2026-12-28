import SquareTransfer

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
variable {K : NNReal} {δ : ℝ}

def lay (c : Curve) (f : ℝ → ℝ) (ψ : Point → ℝ) (x : Point) :=
  ∫ s in Once, f s*ψ (x-c.z s)

def factor (c : Curve) (v : Point) (s : ℝ) := c.d*c.g s*(dotN c v s)^2

theorem RimConvergence.factorCont (l : RimConvergence R φ c) (v : Point) :
    Continuous (factor c v) := (continuous_const.mul l.gCont).mul ((l.dotCont v).pow 2)

theorem RimConvergence.layCont (l : RimConvergence R φ c) (i : Continuous F) (d : Continuous ψ) :
    Continuous (lay c F ψ) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (i.comp continuous_snd).mul (d.comp (continuous_fst.sub (l.cont.comp continuous_snd)))

theorem RimConvergence.shiftLay (l : RimConvergence R φ c) (i : Continuous F) (d : Continuous ψ)
    (w x : Point) : along w (lay c F ψ) x=lay c F (along w ψ) x := by
  have k : Continuous (fun p : ℝ × ℝ => F p.2*ψ (x+p.1 • w-c.z p.2)) :=
    (i.comp continuous_snd).mul (d.comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).sub (l.cont.comp continuous_snd)))
  have a := k.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Twice ×ˢ Once))
  unfold IntegrableOn at a
  rw [←Measure.prod_restrict] at a
  unfold along lay
  rw [integral_integral_swap (f:=fun t s => F s*ψ (x+t • w-c.z s)) a]
  simp only [integral_const_mul,add_sub_right_comm]

theorem RimConvergence.sweepLay (l : RimConvergence R φ c) (i : Continuous F) (d : Continuous ψ)
    (w : Point) : sweep w (lay c F ψ)=lay c F (sweep w ψ) := by
  funext x
  have k (v : Point) : IntegrableOn (fun s => F s*along v ψ (x-c.z s)) Once :=
    (i.mul ((alongCont d v).comp (continuous_const.sub l.cont))).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [sweep,l.shiftLay i d,l.shiftLay i d]
  simp only [lay,sweep,←mul_div_assoc,mul_add,integral_div,integral_add (k _) (k _)]

theorem RimConvergence.outerEval (l : RimConvergence R φ c) (k : SmoothField ψ) (v : Point) :
    (fun x => (Outer c ψ x).eval v)=lay c (factor c v) ψ := by
  funext x
  rw [Outer,Form.boundaryPart,l.boundaryEval (k.reflectField _).diff.continuous,boundaryPair,
    Measure.restrict_congr_set Ico_ae_eq_Icc]
  rfl

theorem RimConvergence.patchOuter (l : RimConvergence R φ c) (k : UnitKernel ψ)
    (a : 0≤h) (e : coreMask m h x) :
    patchP m h (Outer c ψ) (Inner c ψ) x=Outer c (squareAvg h ψ) x := by
  have i := l.bending k.toSmoothField k.pos
  have j := k.toSmoothField
  apply Form.eq_eval
  intro v
  rw [(patchEval i.reg i.inner a e v).1]
  change squareAvg h (fun y => (Outer c ψ y).eval v) x=
    (fun y => (Outer c (squareAvg h ψ) y).eval v) x
  unfold squareAvg
  rw [l.outerEval j,l.outerEval ((j.sweepField (row h)).sweepField (col h)),
    l.sweepLay (l.factorCont _) j.diff.continuous,
    l.sweepLay (l.factorCont _) (sweepContinuous j.diff.continuous _)]

#print axioms RimConvergence.factorCont
#print axioms RimConvergence.layCont
#print axioms RimConvergence.shiftLay
#print axioms RimConvergence.sweepLay
#print axioms RimConvergence.outerEval
#print axioms RimConvergence.patchOuter
end Rhombus
