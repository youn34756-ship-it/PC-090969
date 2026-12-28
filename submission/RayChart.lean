import ExitImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}

def dotN (c : Curve) (v : Point) (s : ℝ) := proj (c.X s) (c.Y s) v
def ray (c : Curve) (v : Point) (x : Point) := c.z x.1+x.2 • v
def window (c : Curve) (v : Point) (h : ℝ) :=
  (Ico (0:ℝ) (1/2) ∩ {s | 0<dotN c v s}) ×ˢ Icc (-h) h

theorem RimConvergence.dotCont (l : RimConvergence R φ c) (v : Point) : Continuous (dotN c v) :=
  (l.rx.2.1.choose_spec.continuous.mul continuous_const).add
    (l.ry.2.1.choose_spec.continuous.mul continuous_const)

theorem RimConvergence.rayCont (l : RimConvergence R φ c) (v : Point) : Continuous (ray c v) :=
  (l.cont.comp continuous_fst).add (continuous_snd.smul continuous_const)

theorem RimConvergence.windowMeas (l : RimConvergence R φ c) (v : Point) (h : ℝ) :
    MeasurableSet (window c v h) :=
  (measurableSet_Ico.inter (isOpen_lt continuous_const (l.dotCont _)).measurableSet).prod
    measurableSet_Icc

theorem rayOffset (c : Curve) (v : Point) (s : ℝ) (x : Point) (t : ℝ) :
    pairing (c.X s) (c.Y s) (c.z s) (x+t • v) =
      pairing (c.X s) (c.Y s) (c.z s) x+t*dotN c v s := by
  simp only [pairing,dotN,proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem rayBase (c : Curve) (v : Point) (s t : ℝ) :
    pairing (c.X s) (c.Y s) (c.z s) (c.z s+t • v) = t*dotN c v s := by
  rw [rayOffset]
  simp [pairing]

theorem RimConvergence.rayLe (l : RimConvergence R φ c) (i : x∈window c v h)
    (j : y∈window c v h) (e : ray c v x=ray c v y) : x.2≤y.2 := by
  have a := oneTurn (Ico_subset_Icc_self i.1.1)
  have b := oneTurn (Ico_subset_Icc_self j.1.1)
  have d := congrArg (pairing (c.X x.1) (c.Y x.1) (c.z x.1)) e
  unfold ray at d
  rw [rayBase,rayOffset] at d
  apply le_of_mul_le_mul_right _ (show 0<dotN c v x.1 from i.1.2)
  linarith only [d,l.normals a b]

theorem RimConvergence.rayInj (l : RimConvergence R φ c) (v : Point) (h : ℝ) :
    InjOn (ray c v) (window c v h) := by
  intro x i y j e
  have d := le_antisymm (l.rayLe i j e) (l.rayLe j i e.symm)
  unfold ray at e
  rw [d] at e
  exact Prod.ext (l.oneCircuit i.1.1 j.1.1 (add_right_cancel e)) d

theorem detCoords (A : Point →L[ℝ] Point) :
    A.det=(A ex).1*(A ey).2-(A ey).1*(A ex).2 := by
  change LinearMap.det A.toLinearMap=_
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,ex,ey]

def rayDer (c : Curve) (v : Point) (x : Point) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(c.d*c.Y x.1),c.d*c.X x.1)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

theorem RimConvergence.rayDiff (l : RimConvergence R φ c) (v x : Point) :
    HasFDerivAt (ray c v) (rayDer c v x) x := by
  have a := (l.velocity x.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have b := ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v).hasFDerivAt (x:=x)
  exact a.add b

theorem rayDet (c : Curve) (v x : Point) :
    (rayDer c v x).det= -(c.d*dotN c v x.1) := by
  rw [detCoords]
  simp [ex,ey,rayDer,dotN,proj]
  ring

#print axioms RimConvergence.dotCont
#print axioms RimConvergence.rayCont
#print axioms RimConvergence.windowMeas
#print axioms rayOffset
#print axioms rayBase
#print axioms RimConvergence.rayLe
#print axioms RimConvergence.rayInj
#print axioms detCoords
#print axioms RimConvergence.rayDiff
#print axioms rayDet
end Rhombus
