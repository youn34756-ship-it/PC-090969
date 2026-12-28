import SecantEstimate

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

def thin (a b η r : ℝ) := Icc a b ×ˢ Icc (η/2) r

theorem thinCompact (a b η r : ℝ) : IsCompact (thin a b η r) :=
  isCompact_Icc.prod isCompact_Icc

theorem evalNeg (A : Form) (v : Point) : A.eval (-v)=A.eval v := by
  simp [Form.eval]

theorem RimConvergence.thinTest (l : RimConvergence R φ c) (p : 0<r) (j : 0<h) :
    ∃ η, 0<η ∧ η<r ∧ ∃ ψ, UnitKernel ψ ∧ fitsScale ψ (h^2) ∧ ∀ s∈Twice,
      deficit c r s ≤ 7*r^3+r*∫ t in Icc (η/2) r, bendingIn c (Inner c ψ) (s,t) := by
  obtain ⟨u,d,q⟩ := l.inwardLower (sq_pos_of_pos p)
  obtain ⟨v,w,e⟩ := exists_between (lt_min p d)
  obtain ⟨y,z⟩ := lt_min_iff.mp e
  obtain ⟨ψ,k,f,b⟩ := tinyApprox l j (mul_pos w (sq_pos_of_pos p))
  refine ⟨v,w,y,ψ,k,f,fun s i => ?_⟩
  have t := (l.bending k.toSmoothField k.pos).descent (c.z s) (-normalV c s) (c.g s) w y
  simp only [←inwardRay,evalNeg] at t
  have n := q v w z s i
  have m := l.defPos (half_pos w).le i
  unfold deficit at m ⊢
  have g := t (by linarith only [n,(abs_le.mp (b (inward c s v))).1])
    (by linarith only [m,(abs_le.mp (b (inward c s (v/2)))).2])
  change r*c.g s-envelope c c.g (inward c s r)≤7*r^3+
    r*∫ t in Icc (v/2) r, (Inner c ψ (inward c s t)).eval (normalV c s)
  linarith only [g,(abs_le.mp (b (inward c s r))).2,
    mul_le_mul_of_nonneg_right y.le (sq_nonneg r)]

theorem RimConvergence.thinIntegral (l : RimConvergence R φ c) (i : Regular Q)
    (d : Icc a b₀⊆Twice) (g : a≤b₀) (n : b₀-a≤1) (p : 0<r)
    (u : ∀ s∈Twice, deficit c r s ≤ 7*r^3+r*∫ t in Icc (η/2) r, bendingIn c Q (s,t)) :
    swept a (deficit c r) b₀ ≤ 7*r^3+r*∫ y in thin a b₀ η r, bendingIn c Q y := by
  have m := (l.bendCont i).continuousOn.integrableOn_compact
    (μ:=(volume : Measure ℝ).prod volume) (thinCompact a b₀ η r)
  have w : IntegrableOn (fun s => ∫ t in Icc (η/2) r, bendingIn c Q (s,t)) (Icc a b₀) := by
    unfold IntegrableOn thin at m
    rw [←Measure.prod_restrict] at m
    exact m.integral_prod_left
  have e : IntegrableOn (fun _ => 7*r^3) (Icc a b₀) := integrableOn_const (by simp)
  have z := setIntegral_mono_on ((l.defCont r).continuousOn.integrableOn_compact isCompact_Icc)
    (e.add (w.const_mul r)) measurableSet_Icc (fun s j => u s (d j))
  simp only [Pi.add_apply,integral_add e (w.const_mul r),integral_const_mul,
    setIntegral_const,Real.volume_real_Icc_of_le g,smul_eq_mul] at z
  rw [swept,Measure.restrict_congr_set Ioc_ae_eq_Icc,thin,
    show (volume : Measure Point)=(volume : Measure ℝ).prod volume from rfl,setIntegral_prod _ m]
  linarith only [z,mul_le_of_le_one_left (by positivity : 0≤7*r^3) n]

#print axioms thinCompact
#print axioms evalNeg
#print axioms RimConvergence.thinTest
#print axioms RimConvergence.thinIntegral
end Rhombus
