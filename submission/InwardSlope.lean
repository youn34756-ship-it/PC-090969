import TubeEstimate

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

variable {η ε : ℝ}

theorem inwardRay (c : Curve) (s r : ℝ) :
    inward c s r=c.z s+r • (-normalV c s) := by
  simp only [←sub_eq_add_neg,smul_neg,←tubeSub c (s,r)];rfl

theorem RimConvergence.inwardLower (l : RimConvergence R φ c) (p : 0<ε) :
    ∃ η₀>0, ∀ η, 0<η → η<η₀ → ∀ s∈Twice,
      η*(c.g s-ε)≤envelope c c.g (inward c s η) := by
  obtain ⟨r,a,q⟩ := l.interiorRadius
  obtain ⟨d,k,z⟩ := l.uniformActive p
  refine ⟨min r d,lt_min a k,fun η b e s i => ?_⟩
  have u := q s i _ b (lt_min_iff.mp e).1
  rw [l.interiorEq] at u
  obtain ⟨t,j,f⟩ := l.active u
  have h := l.nearRim (x:=(s,η)) i b.le
  have y := z s i _ u (h.trans_lt (lt_min_iff.mp e).2) t j f
  rw [dist_eq_norm] at y
  have n := ((c.grad t-c.grad s).le_opNorm (normalV c s)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (l.normNormal i))
  have m := (abs_le.mp (show |c.grad t (normalV c s)-c.grad s (normalV c s)|≤ε from
    n.trans y.le)).2
  have g : c.grad s (normalV c s)= -c.g s := by
    simp [Curve.grad,normalV,←sq]
    linear_combination -c.g s*(l.unit s i)
  rw [g] at m
  have j₁ : c.grad t (normalV c s)= -c.g t*normalDot c s t := by
    simp [Curve.grad,normalV,normalDot];ring
  rw [j₁] at m
  rw [f,support,inwardPair]
  linarith only [mul_le_mul_of_nonneg_left m b.le,
    mul_nonpos_of_nonneg_of_nonpos (c.gpos t).le (l.normals j i)]

theorem tinyApprox (l : RimConvergence R φ c) (a : 0<h) (b : 0<ε) :
    ∃ ψ, UnitKernel ψ ∧ fitsScale ψ (h^2) ∧
    ∀ x, |blur (envelope c c.g) ψ x-envelope c c.g x|≤ε := by
  obtain ⟨K,i⟩ := l.envLip l.gCont
  have n : 0<2*(K:ℝ)+1 := by positivity
  let δ := min (h^2) (ε/(2*K+1))
  have p : 0<δ := by unfold δ;positivity
  obtain ⟨ψ,k,f⟩ := chooseKernel p
  refine ⟨ψ,k,fun x e => (f x e).trans_le (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (by norm_num)),fun x => (k.close i f x).trans ?_⟩
  have y : δ≤ε/(2*K+1) := min_le_right _ _
  rw [le_div_iff₀ n] at y
  linarith

#print axioms inwardRay
#print axioms RimConvergence.inwardLower
#print axioms tinyApprox
end Rhombus
