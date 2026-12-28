import InverseArea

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

theorem tubeSub (c : Curve) (p : Point) :
    tube c p=c.z p.1-p.2 • normalV c p.1 := by ext <;> simp [tube,inward,normalV]

theorem RimConvergence.tubeCont (l : RimConvergence R φ c) : Continuous (tube c) := by
  rw [funext (tubeSub c)]
  exact (l.cont.comp continuous_fst).sub (continuous_snd.smul (l.normalCont.comp continuous_fst))

theorem RimConvergence.depthLip (l : RimConvergence R φ c) (x y : Point) :
    |depth c x-depth c y|≤2*dist x y := by
  have a (v w : Point) : depth c v-depth c w≤2*dist v w := by
    obtain ⟨s,i,e,_⟩ := l.depthMin w
    obtain ⟨_,_,_,b⟩ := l.depthMin v
    have j := (abs_le.mp (pairDiff (l.unit s i) (c.z s) v w)).1
    have t := b s i
    rw [e]
    unfold depthPlane at *
    linarith
  have b := a y x
  rw [dist_comm] at b
  exact abs_le.mpr ⟨by linarith,a x y⟩

theorem RimConvergence.normNormal (l : RimConvergence R φ c) (i : s∈Twice) :
    ‖normalV c s‖≤1 := by
  have d := maxSize (normalV c s)
  have e : sizeSq (normalV c s)=1 := l.unit _ i
  nlinarith

theorem RimConvergence.nearRim (l : RimConvergence R φ c) (i : x.1∈Twice) (p : 0≤x.2) :
    dist (tube c x) (c.z x.1)≤x.2 := by
  rw [tubeSub,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg p]
  exact mul_le_of_le_one_right p (l.normNormal i)

theorem RimConvergence.shortBound (l : RimConvergence R φ c) :
    ∃ D>0, ∀ s∈Twice, ∀ t∈Twice, |s-t|≤1/4 → |s-t|≤D*dist (c.z s) (c.z t) := by
  obtain ⟨D,p,q⟩ := l.shortInverse
  refine ⟨D,p,fun s i t j k => ?_⟩
  rcases lt_trichotomy s t with e|e|e
  · rw [abs_of_neg (sub_neg.mpr e),neg_sub] at k ⊢
    exact q s i t j e k
  · simp [e]
  rw [abs_of_pos (sub_pos.mpr e)] at k ⊢
  rw [dist_comm]
  exact q t j s i e k

def nearBand (c : Curve) (r : ℝ) (x : Point) :=
  x.1∈Twice ∧ 0<x.2 ∧ x.2<r ∧ depth c (tube c x)=x.2

theorem RimConvergence.tubeInverse (l : RimConvergence R φ c) :
    ∃ r>0, ∃ K : NNReal, ∀ x y, nearBand c r x → nearBand c r y → |x.1-y.1|≤1/4 →
    dist x y≤K*dist (tube c x) (tube c y) := by
  obtain ⟨L,p,t⟩ := l.normalLip
  obtain ⟨D,a,w⟩ := l.shortBound
  refine ⟨1/(2*L),by positivity,⟨6*D+2,by positivity⟩,?_⟩
  rintro x y ⟨i,q,k,b⟩ ⟨j,_,_,d⟩ e
  have u := l.depthLip (tube c x) (tube c y)
  rw [b,d] at u
  have m := t _ i _ j
  have n : ‖normalV c x.1-normalV c y.1‖≤L*dist (c.z x.1) (c.z y.1) := by
    simp only [normalV,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    exact (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left
      (abs_nonneg _))).trans m
  have f : x.2*L≤1/2 := by rw [lt_div_iff₀ (by positivity)] at k;linarith
  have z : c.z x.1-c.z y.1=tube c x-tube c y+
      (x.2 • (normalV c x.1-normalV c y.1)+(x.2-y.2) • normalV c y.1) := by
    rw [tubeSub,tubeSub];module
  have g : dist (c.z x.1) (c.z y.1)≤6*dist (tube c x) (tube c y) := by
    have h := norm_add_le (tube c x-tube c y)
      (x.2 • (normalV c x.1-normalV c y.1)+(x.2-y.2) • normalV c y.1)
    have r := norm_add_le (x.2 • (normalV c x.1-normalV c y.1)) ((x.2-y.2) • normalV c y.1)
    rw [←z,←dist_eq_norm,←dist_eq_norm] at h
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos q,Real.norm_eq_abs] at r
    linarith only [h,r,u,mul_le_mul_of_nonneg_left n q.le,mul_le_mul_of_nonneg_right f
      (dist_nonneg (x:=c.z x.1) (y:=c.z y.1)),mul_le_of_le_one_right
      (abs_nonneg (x.2-y.2)) (l.normNormal j)]
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  change _≤(6*D+2)*_ ∧ _≤(6*D+2)*_
  have v := dist_nonneg (x:=tube c x) (y:=tube c y)
  constructor <;> nlinarith [w _ i _ j e]

#print axioms tubeSub
#print axioms RimConvergence.tubeCont
#print axioms RimConvergence.depthLip
#print axioms RimConvergence.normNormal
#print axioms RimConvergence.nearRim
#print axioms RimConvergence.shortBound
#print axioms RimConvergence.tubeInverse
end Rhombus
