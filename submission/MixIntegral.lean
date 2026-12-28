import SpreadMean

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

def normalV (c : Curve) (s : ℝ) : Point := (c.X s,c.Y s)
def lineWeight (c : Curve) (s : ℝ) := c.d*c.g s

theorem RimConvergence.lineCont (l : RimConvergence R φ c) : Continuous (lineWeight c) :=
  continuous_const.mul l.gCont

theorem RimConvergence.normalCont (l : RimConvergence R φ c) : Continuous (normalV c) :=
  l.rx.2.1.choose_spec.continuous.prodMk l.ry.2.1.choose_spec.continuous

theorem RimConvergence.layInt (l : RimConvergence R φ c) (i : Continuous F) (d : Continuous ψ)
    (x : Point) : IntegrableOn (fun s => F s*ψ (x-c.z s)) Once :=
  (i.mul (d.comp (continuous_const.sub l.cont))).continuousOn.integrableOn_compact isCompact_Icc

theorem RimConvergence.outerTrace (l : RimConvergence R φ c) (d : SmoothField ψ) (x : Point) :
    (Outer c ψ x).tr=lay c (lineWeight c) ψ x := by
  rw [Outer,Form.boundaryPart,l.boundaryTraceSum (d.reflectField _).diff.continuous,
    boundaryWeight,Measure.restrict_congr_set Ico_ae_eq_Icc]
  rfl

theorem RimConvergence.mixOuter (l : RimConvergence R φ c) (k : SmoothField ψ)
    (x : Point) (A : Form) : (Outer c ψ x).mix A=
    ∫ s in Once, lineWeight c s*ψ (x-c.z s)*A.eval (normalV c s) := by
  have p (v : Point) : boundaryPair c v (reflected ψ x)=lay c (factor c v) ψ x := by
    rw [boundaryPair,Measure.restrict_congr_set Ico_ae_eq_Icc]
    rfl
  have i (v : Point) := l.layInt (l.factorCont v) k.diff.continuous x
  have e : (Outer c ψ x).mix A=(A.xx-A.xy)*lay c (factor c ex) ψ x+
      A.xy*lay c (factor c (1,1)) ψ x+(A.yy-A.xy)*lay c (factor c ey) ψ x := by
    simp only [Outer,Form.boundaryPart,Form.mix,boundaryMatrix,p];ring
  rw [e]
  unfold lay
  simp only [←integral_const_mul]
  rw [←integral_add ((i ex).const_mul _) ((i (1,1)).const_mul _),
    ←integral_add (f:=fun s => (A.xx-A.xy)*(factor c ex s*ψ (x-c.z s))+
      A.xy*(factor c (1,1) s*ψ (x-c.z s)))
      (((i ex).const_mul _).add ((i (1,1)).const_mul _)) ((i ey).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  simp only [lineWeight,factor,dotN,proj,normalV,ex,ey,Form.eval]
  ring

theorem Form.positive.shifted (i : A.positive) (v w : Point) :
    A.eval v≤2*A.eval w+2*A.tr*sizeSq (v-w) := by
  have a := i (v-2 • w)
  have b := i.upper (v-w)
  simp only [Form.eval,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd] at a b ⊢
  norm_num at a
  linarith

#print axioms RimConvergence.lineCont
#print axioms RimConvergence.normalCont
#print axioms RimConvergence.layInt
#print axioms RimConvergence.outerTrace
#print axioms RimConvergence.mixOuter
#print axioms Form.positive.shifted
end Rhombus
