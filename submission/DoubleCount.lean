import NormalInverse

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

def covered (S : Set Point) (G : Point → Point) (x : Point) (h : ℝ) :=
  S ∩ G ⁻¹' sqBox x h

theorem coveredCompact (p : IsCompact S) (i : Continuous G) (x : Point) (h : ℝ) :
    IsCompact (covered S G x h) := p.inter_right ((sqBoxCompact x h).isClosed.preimage i)

theorem countArea (p : IsCompact S) (i : Continuous G) (d : Continuous f) (a : 0≤h) :
    (∫ x, ∫ y in covered S G x h, f y)=4*h^2*∫ y in S, f y := by
  let U := {z : Point × Point | z.2∈S ∧ dist (G z.2) z.1≤h}
  let g := fun x y => U.indicator (fun z => f z.2) (x,y)
  have c : IsCompact U := by
    let T := (fun z : Point × Point => (G z.1+z.2,z.1)) '' (S ×ˢ sqBox 0 h)
    have k : IsCompact T := (p.prod (sqBoxCompact 0 h)).image
      (((i.comp continuous_fst).add continuous_snd).prodMk continuous_fst)
    refine k.of_isClosed_subset ((p.isClosed.preimage continuous_snd).inter
      (isClosed_le ((i.comp continuous_snd).dist continuous_fst) continuous_const)) ?_
    intro z r
    exact ⟨(z.2,z.1-G z.2),⟨r.1,sqBoxMem.mpr (by
      rw [dist_zero_right,←dist_eq_norm,dist_comm];exact r.2)⟩,by simp⟩
  have v : Integrable (Function.uncurry g) ((volume : Measure Point).prod volume) :=
    ((d.comp continuous_snd).continuousOn.integrableOn_compact c).integrable_indicator
      c.measurableSet
  have r (x) : (∫ y in covered S G x h, f y)=∫ y, g x y := by
    rw [←integral_indicator (coveredCompact p i x h).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases b : y∈covered S G x h
    · have e : (x,y)∈U := ⟨b.1,sqBoxMem.mp b.2⟩
      exact (indicator_of_mem b f).trans (indicator_of_mem e (fun z => f z.2)).symm
    have e : (x,y)∉U := fun k => b ⟨k.1,sqBoxMem.mpr k.2⟩
    exact (indicator_of_notMem b f).trans (indicator_of_notMem e (fun z => f z.2)).symm
  have e (y) : (∫ x, g x y)=4*h^2*S.indicator f y := by
    by_cases b : y∈S
    · have m : (fun x => g x y)=(sqBox (G y) h).indicator (fun _ => f y) := by
        ext x
        simp [g,U,Set.indicator,b,sqBoxMem,dist_comm x (G y)]
      rw [m,integral_indicator (sqBoxCompact _ _).measurableSet,setIntegral_const,
        sqBoxArea _ a,smul_eq_mul,indicator_of_mem b]
    simp [g,U,Set.indicator,b]
  simp only [r]
  rw [integral_integral_swap v]
  simp only [e,integral_const_mul,integral_indicator p.measurableSet]

theorem countBound (p : IsCompact S) (i : Continuous G) (d : Continuous f) (a : 0≤h)
    (j : Integrable u) (q : ∀ y, 0≤f y)
    (b : ∀ x, (∫ y in covered S G x h, f y)≤u x) :
    4*h^2*∫ y in S, f y≤mass u := by
  rw [←countArea p i d a]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg (fun y => q y))
    j (Eventually.of_forall b)

#print axioms coveredCompact
#print axioms countArea
#print axioms countBound
end Rhombus
