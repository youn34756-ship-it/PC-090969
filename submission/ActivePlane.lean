import ContactSlope

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def support (c : Curve) (s : ℝ) (z : Point) := -c.g s * pairing (c.X s) (c.Y s) (c.z s) z
def Curve.grad (c : Curve) (s : ℝ) : Point →L[ℝ] ℝ :=
  (-c.g s) • (c.X s • ContinuousLinearMap.fst ℝ ℝ ℝ + c.Y s • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem RimConvergence.gradCont (l : RimConvergence R φ c) : Continuous c.grad :=
  l.gCont.neg.smul ((l.rx.2.1.choose_spec.continuous.smul continuous_const).add
    (l.ry.2.1.choose_spec.continuous.smul continuous_const))

theorem RimConvergence.supportCont (l : RimConvergence R φ c) :
    Continuous (fun p : ℝ × Point => support c p.1 p.2) := by
  have x := l.rx.2.1.choose_spec.continuous
  have y := l.ry.2.1.choose_spec.continuous
  have z := l.cont
  have v := l.gCont
  unfold support pairing
  exact (v.neg.comp continuous_fst).mul (((x.comp continuous_fst).mul
    (continuous_snd.fst.sub (z.fst.comp continuous_fst))).add ((y.comp continuous_fst).mul
    (continuous_snd.snd.sub (z.snd.comp continuous_fst))))

theorem supportGrad (c : Curve) (s : ℝ) (z : Point) :
    HasFDerivAt (support c s) (c.grad s) z := by
  have x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const (c.z s).1
  have y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const (c.z s).2
  exact ((x.const_smul (c.X s)).add (y.const_smul (c.Y s))).const_smul (-c.g s)

theorem RimConvergence.active (l : RimConvergence R φ c) {z : Point}
    (u : 0<envelope c c.g z) : ∃ s∈Twice, envelope c c.g z = support c s z := by
  obtain ⟨s,i,e⟩ := l.attain l.gCont z
  exact ⟨s,i,le_antisymm (envSupports u i) ((le_max_right _ _).trans_eq e.symm)⟩

theorem RimConvergence.activeGrad (l : RimConvergence R φ c) {z : Point}
    (u : 0<envelope c c.g z) (i : s∈Twice) (p : envelope c c.g z=support c s z)
    (d : DifferentiableAt ℝ (envelope c c.g) z) :
    fderiv ℝ (envelope c c.g) z=c.grad s := by
  have m : IsLocalMax (fun y => envelope c c.g y-support c s y) z := by
    filter_upwards [l.cap.cont.continuousAt.eventually (lt_mem_nhds u)] with y h
    rw [p,sub_self]
    exact sub_nonpos.mpr (envSupports h i)
  exact sub_eq_zero.mp (m.hasFDerivAt_eq_zero (d.hasFDerivAt.sub (supportGrad c s z)))

#print axioms RimConvergence.gradCont
#print axioms RimConvergence.supportCont
#print axioms supportGrad
#print axioms RimConvergence.active
#print axioms RimConvergence.activeGrad
end Rhombus
