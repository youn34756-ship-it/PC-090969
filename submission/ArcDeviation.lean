import ArcImports

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

abbrev Rim := Ioc (0 : ℝ) 1
abbrev arc (x h : ℝ) := Ioc x (x+h)
def arcMean (f : ℝ → ℝ) (x h : ℝ) := (∫ t in arc x h, f t)/h
def arcError (f : ℝ → ℝ) (x h : ℝ) :=
  ∫ t in arc x h, |f t - arcMean f x h|

structure ArcControl (F : ℕ → ℝ → ℝ) (B C : ℝ) : Prop where
  pos : 0 < C
  ints : ∀ j, IntegrableOn (F j) Rim
  bound : ∀ j, (∫ t in Rim, |F j t|) ≤ B
  osc : ∀ h : ℝ, 0<h → ∀ᶠ j in atTop, ∀ x, 0≤x → x+h≤1 → arcError (F j) x h ≤ C*h^2

variable {f g : ℝ → ℝ} {x h : ℝ}

theorem arcSub (p : 0≤x) (q : x+h≤1) : arc x h ⊆ Rim := Ioc_subset_Ioc p q

theorem arcConst (p : 0<h) (x c : ℝ) :
    (∫ _t in arc x h, c)=h*c := by
  rw [setIntegral_const,arc,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left p.le,smul_eq_mul]

theorem arcIntegral (p : 0<h) (f : ℝ → ℝ) (x : ℝ) :
    (∫ t in arc x h, f t)=h*arcMean f x h := by
  rw [arcMean,mul_div_cancel₀ _ p.ne']

theorem arcDist (a : IntegrableOn f (arc x h)) (b : IntegrableOn g (arc x h)) (p : 0<h) :
    (∫ t in arc x h, |f t-g t|) ≤ arcError f x h +
      |(∫ t in arc x h, f t)-(∫ t in arc x h, g t)| + arcError g x h := by
  let u := arcMean f x h
  let v := arcMean g x h
  have fu : IntegrableOn (fun t => |f t-u|) (arc x h) :=
    (a.sub (integrableOn_const (C:=u) (by simp [arc,Real.volume_Ioc]))).abs
  have gv : IntegrableOn (fun t => |g t-v|) (arc x h) :=
    (b.sub (integrableOn_const (C:=v) (by simp [arc,Real.volume_Ioc]))).abs
  have c : IntegrableOn (fun _t => |u-v|) (arc x h) := integrableOn_const (by simp [arc,Real.volume_Ioc])
  have e : |(∫ t in arc x h, f t)-(∫ t in arc x h, g t)|=(∫ _t in arc x h, |u-v|) := by
    rw [arcConst p,arcIntegral p f,arcIntegral p g,←mul_sub,abs_mul,abs_of_pos p]
  have d : IntegrableOn (fun t => |f t-u| + |u-v|) (arc x h) := fu.add c
  rw [e,arcError,arcError,←integral_add fu c,←integral_add d gv]
  apply integral_mono (a.sub b).abs ((fu.add c).add gv)
  intro t
  change |f t-g t| ≤ |f t-u| + |u-v| + |g t-v|
  rw [abs_sub_comm (g t) v]
  exact (abs_sub_le _ v _).trans (add_le_add (abs_sub_le _ u _) le_rfl)

#print axioms arcSub
#print axioms arcConst
#print axioms arcIntegral
#print axioms arcDist
end Rhombus
