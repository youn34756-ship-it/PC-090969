import TubeCurvature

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


def nearbyNormals (c : Curve) (L : ℝ) :=
  ∀ s∈Twice, ∀ t∈Twice, sizeSq (normalV c s-normalV c t)≤L*dist (c.z s) (c.z t)^2

def substantial (c : Curve) (β : ℝ) :=
  ∀ h, 0<h → h≤1/4 → ∀ ψ, UnitKernel ψ → fitsScale ψ (h^2) →
    ∀ s∈Twice, ∀ x, dist x (c.z s)≤h/4 → β≤h*(Outer c (squareAvg h ψ) x).tr

theorem localCancel (p : B.positive) (q : A.positive)
    (e : (A.eval v-2*A.tr*C)*B.tr≤2*B.mix A)
    (a : 0<h) (b : 0<β) (j : β≤h*B.tr)
    (n : A.tr≤B.tr+2*K/h) :
    A.eval v≤(2+2*K/β)*B.slack A+2*C*A.tr := by
  have r : 0<B.tr := pos_of_mul_pos_right (b.trans_le j) a.le
  have u : B.tr+A.tr≤(2+2*K/β)*B.tr := by
    have t : 2*K/h≤2*K/β*B.tr := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left j K.coe_nonneg]
    linarith
  have m := p.control q u
  apply le_of_mul_le_mul_right _ r
  linarith only [e,m]

theorem RimConvergence.patchCurvature (l : RimConvergence R φ c) (i : LipschitzWith K (envelope c c.g))
    (p : nearbyNormals c L) (n : 0<L) (b : substantial c β) (j : 0<β)
    (k : UnitKernel ψ) (a : 0<h) (f : fitsScale ψ (h^2)) (u : h≤1/4)
    (e : coreMask m h x) (g : s∈Twice) (t : dist x (c.z s)≤h/4) :
    squareAvg h (fun y => (Inner c ψ y).eval (normalV c s)) x≤
      (2+2*K/β)*waste m h c ψ x+2*(L*(3*h)^2)*squareAvg h (traceF (Inner c ψ)) x := by
  have o := l.bending k.toSmoothField k.pos
  have y := o.patchField m h
  rw [←(patchEval o.reg o.inner a.le e (normalV c s)).2,
    ←(patchTrace o.reg o.inner a.le e).2,waste,remainder]
  apply localCancel (y.pos x) (y.sub x) _ a j _
    (o.traceDiff (k.lip i) a e)
  · rw [l.patchOuter k a.le e]
    apply l.mixLower (k.meanField h) (k.meanPos h) (y.sub x)
    intro r d v
    have z : dist x (c.z r)≤2*h := by
      rw [dist_eq_norm]
      exact le_of_not_gt fun h' => v (k.away a f u h')
    have q : dist (c.z s) (c.z r)≤3*h := by
      linarith [dist_triangle_left (c.z s) (c.z r) x,dist_comm x (c.z s),dist_comm x (c.z r)]
    exact (p s g r (oneTurn d)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg q _) n.le)
  rw [l.patchOuter k a.le e]
  exact b _ a u ψ k f s g x t

#print axioms localCancel
#print axioms RimConvergence.patchCurvature
end Rhombus
