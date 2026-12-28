import RegionCost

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


theorem RimConvergence.meanTrace (l : RimConvergence R φ c) (k : UnitKernel ψ) (h : ℝ) :
    Integrable (squareAvg h (traceF (Inner c ψ))) ∧
    mass (squareAvg h (traceF (Inner c ψ)))=1 := by
  have i := l.bending k.toSmoothField k.pos
  have a := i.inner.tr
  refine ⟨((a.mean _).mean _).int,?_⟩
  rw [squareAvg,(a.mean _).massMean,a.massMean,←i.balance]
  have e := l.initialCost k.toSmoothField k.pos
  rw [i.totalMass,k.unit] at e
  linarith

theorem regionMass (l : RimConvergence R φ c) (k : UnitKernel ψ)
    (i : Integrable (waste m h c ψ)) (D : NNReal) (L R₀ : ℝ) :
    Integrable (regionRate m c h ψ D L R₀) ∧ mass (regionRate m c h ψ D L R₀)=
      (D:ℝ)^2*(4*h^2*(2*R₀*mass (waste m h c ψ)+6*(L*(3*h)^2))) := by
  obtain ⟨a,b⟩ := l.meanTrace k h
  have u := i.const_mul (2*R₀)
  have v := a.const_mul (6*(L*(3*h)^2))
  refine ⟨((u.add v).const_mul (4*h^2)).const_mul _,?_⟩
  unfold mass regionRate
  simp only [integral_const_mul,integral_add u v]
  unfold mass at b
  rw [b,mul_one]

def tubeCost (D : NNReal) (L R₀ C : ℝ) :=
  64*(D:ℝ)^2*(2*R₀*(16+11236*C)+54*L)+1

theorem RimConvergence.tubeEstimate (l : RimConvergence R φ c) (eq : pressure*optimum=10)
    (i : LipschitzWith K (envelope c c.g)) (p : nearbyNormals c L) (n : 0<L)
    (b : substantial c β) (j : 0<β) (k : UnitKernel ψ) (a : 0<h)
    (f : fitsScale ψ (h^2)) (u : h≤1/4)
    (q : IsCompact S) (r₀ : regionOK m c h S)
    (d : ∀ y∈S, ∀ z∈S, dist y z≤D*dist (tube c y) (tube c z))
    (g : ∀ y, m.fee y≤C) (o : 0<C) (r₁ : C*h^2≤1) :
    (∫ y in S, bendingIn c (Inner c ψ) y)≤tubeCost D L (2+2*K/β) C*h^2 := by
  obtain ⟨w,_,t⟩ := l.localSlack eq k.toSmoothField k.pos a (by linarith) f g o r₁
  rw [k.unit,mul_one] at t
  have y := l.bending k.toSmoothField k.pos
  obtain ⟨z,e⟩ := regionMass l k w D L (2+2*K/β)
  have r := countBound q l.tubeCont (l.bendCont y.inner) (by positivity : 0≤h/8)
    z (fun x => y.sub _ _) (l.regionCost i p n b j k a f u q r₀ d)
  rw [e] at r
  apply le_of_mul_le_mul_left _ (by positivity : 0<h^2)
  unfold tubeCost
  linarith only [r,mul_le_mul_of_nonneg_left t
    (show 0≤(D:ℝ)^2*h^2*(2+2*K/β) by positivity),show 0<h^4 by positivity]

#print axioms RimConvergence.meanTrace
#print axioms regionMass
#print axioms RimConvergence.tubeEstimate
end Rhombus
