import PairedArea

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {S : Set Point} {m w q : ℝ}


theorem RimConvergence.spanAngle (l : RimConvergence R φ c) (p : 0≤t)
    (e : Prod.fst '' levelCore c t=Icc (m-w) (m+w))
    (h : q∈Icc 0 w) {θ : ℝ} (r : θ∈quadrant) :
    pairedSpan (levelCore c t) m q * sin θ + 4*q*cos θ ≤ budget c θ - 4*t := by
  obtain ⟨a,b,x,y,i,j,u,v,d⟩ := pairedPoints (l.levelCompact p) e h
  have z := mul_le_mul_of_nonneg_right d (trigPos r).1
  have A := l.width p i v (a:=cos θ) (b:=sin θ) (by rw [add_comm,sin_sq_add_cos_sq])
  have B := l.width p u j (a:= -cos θ) (b:=sin θ) (by rw [neg_sq,add_comm,sin_sq_add_cos_sq])
  simp only [proj] at A B
  rw [←l.budgetEq r]
  linarith only [z,A,B]

theorem RimConvergence.spanWall (l : RimConvergence R φ c) (p : 0≤t)
    (e : Prod.fst '' levelCore c t=Icc (m-w) (m+w))
    (h : q∈Icc 0 w) :
    pairedSpan (levelCore c t) m q + 2*q ≤ 2*√5*(plateRadius-t) := by
  obtain ⟨a,b,x,y,i,j,u,v,d⟩ := pairedPoints (l.levelCompact p) e h
  have A := l.levelWall p i
  have B := l.levelWall p j
  have C := l.levelWall p u
  have D := l.levelWall p v
  dsimp only at A B C D
  linarith only [d,A,B,C,D,le_abs_self (m+q),neg_le_abs (m-q),
    le_abs_self a,neg_le_abs b,le_abs_self x,neg_le_abs y]

structure Slices (f W : ℝ → ℝ) (w d p : ℝ) : Prop where
  pos : ∀ q, 0≤f q
  int : ∀ a b, IntervalIntegrable f volume a b
  win : IntervalIntegrable W volume 0 (π/2)
  mean : (∫ θ in (0:ℝ)..π/2, W θ) = p
  angle : ∀ q∈Icc 0 w, ∀ θ∈quadrant, f q * sin θ + 4*q*cos θ ≤ W θ
  wall : ∀ q∈Icc 0 w, f q + 2*q ≤ 2*√5*d

theorem RimConvergence.slices (l : RimConvergence R φ c) (p : 0≤t)
    (k : (levelCore c t).Nonempty) :
    ∃ f W : ℝ → ℝ, ∃ w≥0, Slices f W w (plateRadius-t) (c.d/2-2*π*t) ∧
      volume.real (levelCore c t) = ∫ q in (0:ℝ)..w, f q := by
  obtain ⟨m,w,u,e⟩ := centeredSpan (l.levelCompact p) k (levelConvex c t)
  refine ⟨pairedSpan (levelCore c t) m,fun θ => budget c θ-4*t,w,u,
    ⟨fun _ => add_nonneg measureReal_nonneg measureReal_nonneg,pairedInt (l.levelCompact p) _,l.budgetInt.sub intervalIntegrable_const,?_,
      fun _ h _ r => l.spanAngle p e h r,fun _ h => l.spanWall p e h⟩,
        (pairedArea (l.levelCompact p) u e).symm⟩
  rw [intervalIntegral.integral_sub l.budgetInt intervalIntegrable_const,
    l.meanBudget,intervalIntegral.integral_const,smul_eq_mul]
  ring

#print axioms RimConvergence.spanAngle
#print axioms RimConvergence.spanWall
#print axioms RimConvergence.slices
end Rhombus
