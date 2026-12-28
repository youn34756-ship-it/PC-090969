import PatchCurvature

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

variable {L β : ℝ}
variable {D : NNReal}


def regionOK (m : Mask) (c : Curve) (h : ℝ) (S : Set Point) :=
  ∀ y∈S, y.1∈Twice ∧ 0≤y.2 ∧ y.2≤h/8 ∧ ∀ x, dist x (c.z y.1)≤h/4 → coreMask m h x

def regionRate (m : Mask) (c : Curve) (h : ℝ) (ψ : Point → ℝ) (D : NNReal)
    (L R₀ : ℝ) (x : Point) :=
  (D:ℝ)^2*(4*h^2*(2*R₀*waste m h c ψ x+
    6*(L*(3*h)^2)*squareAvg h (traceF (Inner c ψ)) x))

theorem avgTracePos (l : RimConvergence R φ c) (k : UnitKernel ψ) (h : ℝ) (x : Point) :
    0≤squareAvg h (traceF (Inner c ψ)) x :=
  sweepNonneg (sweepNonneg (fun y => ((l.bending k.toSmoothField k.pos).sub y).tr) _) _ x

theorem RimConvergence.regionCost (l : RimConvergence R φ c)
    (i : LipschitzWith K (envelope c c.g)) (p : nearbyNormals c L) (n : 0<L)
    (b : substantial c β) (j : 0<β) (k : UnitKernel ψ) (a : 0<h)
    (f : fitsScale ψ (h^2)) (u : h≤1/4)
    (q : IsCompact S) (r₀ : regionOK m c h S)
    (d : ∀ y∈S, ∀ z∈S, dist y z≤D*dist (tube c y) (tube c z)) (x : Point) :
    (∫ y in covered S (tube c) x (h/8), bendingIn c (Inner c ψ) y)≤
    regionRate m c h ψ D L (2+2*K/β) x := by
  have o := l.bending k.toSmoothField k.pos
  have y := o.patchField m h
  have z : 0≤waste m h c ψ x := y.leftover.2.1 x
  have t := avgTracePos l k h x
  have g (v) (w : v∈covered S (tube c) x (h/8)) : dist x (c.z v.1)≤h/4 := by
    obtain ⟨r,s,e,_⟩ := r₀ v w.1
    linarith only [sqBoxMem.mp w.2,l.nearRim r s,e,dist_triangle x (tube c v) (c.z v.1),
      dist_comm (tube c v) x]
  rcases (covered S (tube c) x (h/8)).eq_empty_or_nonempty with e|⟨v,w⟩
  · rw [e,setIntegral_empty]
    unfold regionRate
    positivity
  obtain ⟨r,_,_,vv⟩ := r₀ v w.1
  have e := l.patchCurvature i p n b j k a f u (vv _ (g v w)) r (g v w)
  have c₁ : 0≤L*(3*h)^2 := by positivity
  apply (l.bendCost o.inner o.sub q d a c₁ x (normalV c v.1) ?_).trans
  · unfold regionRate
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [e]
  intro y z'
  have m' : dist (c.z y.1) (c.z v.1)≤3*h := by
    linarith [g y z',g v w,dist_triangle (c.z y.1) x (c.z v.1),dist_comm x (c.z y.1)]
  exact (p _ (r₀ y z'.1).1 _ r).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg m' _) n.le)

#print axioms avgTracePos
#print axioms RimConvergence.regionCost
end Rhombus
