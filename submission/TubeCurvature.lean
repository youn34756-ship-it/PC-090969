import DoubleCount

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
variable {S : Set Point} {G : Point → Point} {a b₀ r : ℝ}

theorem Regular.evalCont (i : Regular Q) {n : Point → Point} (p : Continuous n)
    (q : Continuous G) : Continuous (fun x => (Q (G x)).eval (n x)) := by
  simp only [←Form.threeEval (Q (G _)) (n _)]
  unfold three
  have r (v) := (i.ev v).cont.comp q
  exact ((((p.fst.pow 2).sub (p.fst.mul p.snd)).mul (r ex)).add
    ((p.fst.mul p.snd).mul (r (1,1)))).add
    (((p.snd.pow 2).sub (p.fst.mul p.snd)).mul (r ey))

def bendingIn (c : Curve) (Q : Point → Form) (y : Point) :=
  (Q (tube c y)).eval (normalV c y.1)

theorem RimConvergence.bendCont (l : RimConvergence R φ c) (i : Regular Q) :
    Continuous (bendingIn c Q) := i.evalCont (l.normalCont.comp continuous_fst) l.tubeCont

theorem insideAverage (i : Continuous G) (k : IsCompact S) (j : Supported f)
    (p : ∀ z, 0≤f z) (a : 0<h) (x : Point)
    (d : ∀ y∈S, ∀ z∈S, dist y z≤K*dist (G y) (G z)) :
    (∫ z in covered S G x (h/8), f (G z))≤(K:ℝ)^2*(4*h^2*squareAvg h f x) := by
  let V := covered S G x (h/8)
  have n : ∀ y∈V, ∀ z∈V, dist y z≤K*dist (G y) (G z) :=
    fun y b z r => d y b.1 z r.1
  have m := (sqBoxCompact x h).measurableSet
  have u := inverseIntegral i n (j.int.indicator m)
    (fun y => indicator_nonneg (fun z _ => p z) y)
  rw [mass,integral_indicator m] at u
  rw [squareIntegral a j.cont]
  apply le_trans _ u
  apply le_of_eq
  apply setIntegral_congr_fun (coveredCompact k i x _).measurableSet
  intro y e
  exact (indicator_of_mem (show G y∈sqBox x h from sqBoxMem.mpr
    ((sqBoxMem.mp e.2).trans (by linarith))) f).symm

theorem RimConvergence.bendCost (l : RimConvergence R φ c) (i : Regular Q)
    (q : ∀ y, (Q y).positive) (k : IsCompact S)
    (d : ∀ y∈S, ∀ z∈S, dist y z≤K*dist (tube c y) (tube c z))
    (a : 0<h) (e : 0≤C) (x v : Point)
    (n : ∀ y∈covered S (tube c) x (h/8), sizeSq (normalV c y.1-v)≤C) :
    (∫ z in covered S (tube c) x (h/8), bendingIn c Q z)≤
    (K:ℝ)^2*(4*h^2*(2*squareAvg h (fun y => (Q y).eval v) x+
      2*C*squareAvg h (traceF Q) x)) := by
  have r := coveredCompact k l.tubeCont x (h/8)
  have u := ((i.ev v).cont.comp l.tubeCont).continuousOn.integrableOn_compact (μ:=volume) r
  have t := (i.tr.cont.comp l.tubeCont).continuousOn.integrableOn_compact (μ:=volume) r
  have b := u.const_mul (2:ℝ)
  have f := t.const_mul (2*C)
  apply le_trans (setIntegral_mono_on
    ((l.bendCont i).continuousOn.integrableOn_compact r) (b.add f) r.measurableSet ?_) ?_
  · intro y j
    simp only [Pi.add_apply,Function.comp_apply,traceF,bendingIn]
    linarith only [(q (tube c y)).shifted (normalV c y.1) v,
      mul_le_mul_of_nonneg_left (n y j) (q (tube c y)).tr]
  simp only [Pi.add_apply,integral_add b f,integral_const_mul]
  simp only [Function.comp_apply]
  have g := insideAverage l.tubeCont k (i.ev v) (fun y => q y v) a x d
  have o := insideAverage l.tubeCont k i.tr (fun y => (q y).tr) a x d
  linarith only [g,mul_le_mul_of_nonneg_left o e]

#print axioms Regular.evalCont
#print axioms RimConvergence.bendCont
#print axioms insideAverage
#print axioms RimConvergence.bendCost
end Rhombus
