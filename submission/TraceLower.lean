import SpreadKernel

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

theorem RimConvergence.speedBound (l : RimConvergence R φ c) (i : s∈Twice) (j : t∈Twice) :
    dist (c.z s) (c.z t) ≤ 2*c.d*|s-t| := by
  have a : squareDist (c.z s) (c.z t)≤2*c.d^2*(s-t)^2 := by
    rcases lt_trichotomy s t with e|e|e
    · rw [←neg_sub t s,neg_sq];exact l.arcLength i j e
    · simp [e,squareDist]
    rw [squareSwap];exact l.arcLength j i e
  have b := squareLower (c.z s) (c.z t)
  have p := l.speedGood
  have e : dist (c.z s) (c.z t)^2 ≤ (2*c.d*|s-t|)^2 := by
    rw [mul_pow,sq_abs]
    linarith only [b,a,mul_nonneg (sq_nonneg c.d) (sq_nonneg (s-t))]
  exact le_of_sq_le_sq e (by positivity)

theorem smallArc (i : s∈Once) (p : 0<h) (q : h≤1/4) :
    ∃ a : ℝ, Icc a (a+h)⊆Once ∧ ∀ t∈Icc a (a+h), |s-t|≤h := by
  rcases le_total s (1/4) with r|r
  · exact ⟨s,Icc_subset_Icc i.1 (by linarith),fun t j => abs_le.mpr
      ⟨by linarith [j.2],by linarith [j.1]⟩⟩
  exact ⟨s-h,Icc_subset_Icc (by linarith) (by linarith [i.2]),
    fun t j => abs_le.mpr ⟨by linarith [j.2],by linarith [j.1]⟩⟩

theorem RimConvergence.outerLower (l : RimConvergence R φ c) :
    ∃ β>0, ∀ h, 0<h → h≤1/4 → ∀ ψ, UnitKernel ψ → fitsScale ψ (h^2) →
    ∀ s∈Twice, ∀ x, dist x (c.z s)≤h/4 →
    β≤h*(Outer c (squareAvg h ψ) x).tr := by
  obtain ⟨D,p,g⟩ := compactThreshold (isCompact_Icc : IsCompact Once)
    l.lineCont (fun t _ => mul_pos l.speedGood (c.gpos t))
  have u := l.speedGood
  let b := 1/(8*c.d+1)
  have k : 0<b := by unfold b;positivity
  have m : b≤1 := by unfold b; rw [div_le_iff₀ (by positivity)];linarith
  have n : 2*c.d*b≤1/4 := by unfold b;rw [←mul_div_assoc,div_le_iff₀ (by positivity)];linarith
  refine ⟨D*b/4,by positivity,fun h a i ψ j f s q x e => ?_⟩
  obtain ⟨r,z,_,_,w⟩ := l.reduce q
  rw [w] at e
  obtain ⟨v,t,y⟩ := smallArc z (mul_pos k a) ((mul_le_of_le_one_left a.le m).trans i)
  let F := fun r => lineWeight c r*squareAvg h ψ (x-c.z r)
  have d : IntegrableOn F Once := l.layInt l.lineCont (squareCont j.diff.continuous _) _
  have low : (∫ _ in Icc v (v+b*h), D) ≤ 4*h^2*∫ r in Once, F r := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (setIntegral_mono_set d
      (Eventually.of_forall fun r => mul_nonneg (mul_pos u (c.gpos r)).le (j.meanPos _ _))
      (Eventually.of_forall t)) (by positivity))
    rw [←integral_const_mul]
    apply setIntegral_mono_on (integrableOn_const (by simp)) ((d.mono_set t).const_mul _)
      measurableSet_Icc
    intro r' o
    have s1 := (l.speedBound (oneTurn z) (oneTurn (t o))).trans
      (mul_le_mul_of_nonneg_left (y r' o) (by positivity))
    have s2 : ‖x-c.z r'‖≤h/2 := by
      rw [←dist_eq_norm]
      linarith only [e,s1,mul_le_mul_of_nonneg_right n a.le,dist_triangle x (c.z r) (c.z r')]
    dsimp only [F]
    rw [mul_left_comm,j.center a f i s2,mul_one]
    exact g r' (t o)
  rw [setIntegral_const,
    Real.volume_real_Icc_of_le (by nlinarith),smul_eq_mul] at low
  rw [l.outerTrace (j.meanField h)]
  change D*b/4 ≤ h*(∫ r in Once, F r)
  apply le_of_mul_le_mul_left _ a
  linarith only [low]

#print axioms RimConvergence.speedBound
#print axioms smallArc
#print axioms RimConvergence.outerLower
end Rhombus
