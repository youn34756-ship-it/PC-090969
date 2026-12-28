import RayIntegral

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

theorem dotFlip (c : Curve) (v : Point) (s : ℝ) : dotN c (-v) s= -dotN c v s := by
  simp [dotN,proj,add_comm]

theorem RimConvergence.densityInt (l : RimConvergence R φ c) (v : Point) (f : Continuous F) :
    IntegrableOn (density c v F) (Ico (0:ℝ) (1/2)) :=
  ((l.densityCont v f).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem RimConvergence.combine (l : RimConvergence R φ c) (v : Point) (f : Continuous F) :
    (∫ s in Ico (0:ℝ) (1/2) ∩ {s|0<dotN c v s}, density c v F s)+
    (∫ s in Ico (0:ℝ) (1/2) ∩ {s|0<dotN c (-v) s}, density c (-v) F s)=
    ∫ s in Ico (0:ℝ) (1/2), density c v F s := by
  have e : density c (-v) F=density c v F := by
    ext s
    simp [density,dotFlip]
  rw [e,←setIntegral_union _ (measurableSet_Ico.inter
    (isOpen_lt continuous_const (l.dotCont (-v))).measurableSet)
    ((l.densityInt v f).mono_set inter_subset_left) ((l.densityInt v f).mono_set inter_subset_left)]
  · rw [←inter_union_distrib_left,←setIntegral_indicator
      ((isOpen_lt continuous_const (l.dotCont v)).measurableSet.union
        (isOpen_lt continuous_const (l.dotCont (-v))).measurableSet)]
    apply setIntegral_congr_fun measurableSet_Ico
    intro s _
    by_cases d : dotN c v s=0
    · simp [Set.indicator,density,dotFlip,d]
    apply indicator_of_mem
    simp [dotFlip]
    exact Ne.symm d
  refine disjoint_left.mpr fun s i j => ?_
  have m : 0<dotN c (-v) s := j.2
  rw [dotFlip] at m
  exact (not_lt.mpr (neg_pos.mp m).le) i.2

theorem RimConvergence.imageMeas (l : RimConvergence R φ c) (v : Point) (h : ℝ) :
    MeasurableSet (ray c v '' window c v h) :=
  measurable_image_of_fderivWithin (l.windowMeas _ _)
    (fun x _ => (l.rayDiff v x).hasFDerivWithinAt) (l.rayInj v h)

theorem RimConvergence.exitEstimate (l : RimConvergence R φ c) (a : 0<h)
    (i : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ x, 0≤ψ x) (f : Continuous F)
    (e : ∀ s t, |t|≤h → ψ (c.z s+t • v)≤F s) :
    (∫ x, gapAt c v h x*ψ x)≤(∫ s in Ico (0:ℝ) (1/2), density c v F s)*h^2 := by
  have r := l.rayIntegral a i p f (v:=v) (fun x j => e _ _ (abs_le.mpr j.2))
  have b := l.rayIntegral a i p f (v:=-v) (fun x j => by
    simpa [ray] using e x.1 (-x.2) (by rw [abs_neg];exact abs_le.mpr j.2))
  simp only [gapFlip] at b
  rw [←l.combine v f,add_mul]
  apply le_trans _ (add_le_add r b)
  let u := fun x => gapAt c v h x*ψ x
  have m : Integrable u := ((l.gapCont v h).mul i).integrable_of_hasCompactSupport k.mul_left
  rw [←integral_indicator (l.imageMeas v h),←integral_indicator (l.imageMeas (-v) h),
    ←integral_add (m.indicator (l.imageMeas v h)) (m.indicator (l.imageMeas (-v) h))]
  apply integral_mono m ((m.indicator (l.imageMeas v h)).add (m.indicator (l.imageMeas (-v) h)))
  intro x
  rw [Pi.add_apply]
  by_cases q : 0<gapAt c v h x
  · rcases l.gapCover a.le q with d|d
    · rw [indicator_of_mem d]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (p _)) _)
    rw [indicator_of_mem d]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (p _)) _)
  have z : u x=0 := by unfold u;rw [le_antisymm (le_of_not_gt q) (le_max_left _ _),zero_mul]
  simp [indicator,z]

#print axioms dotFlip
#print axioms RimConvergence.densityInt
#print axioms RimConvergence.combine
#print axioms RimConvergence.imageMeas
#print axioms RimConvergence.exitEstimate
end Rhombus
