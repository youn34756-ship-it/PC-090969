import ArcTransfer

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def primitive (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, g t

structure ArcRegular (g : ℝ → ℝ) (C : ℝ) : Prop where
  ints : IntegrableOn g Rim
  osc : ∀ x h, 0<h → 0≤x → x+h≤1 → arcError g x h ≤ C*h^2

variable {g : ℝ → ℝ} {x y h a C : ℝ}

theorem ArcRegular.slopeEq (r : ArcRegular g C) (p : 0<h) (i : 0≤x) (j : x+h≤1) :
    slope (primitive g) x (x+h)=arcMean g x h := by
  have q (w : ℝ) (l : 0≤w) (u : w≤1) : IntervalIntegrable g volume 0 w :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr (r.ints.mono_set (Ioc_subset_Ioc le_rfl u))
  rw [slope_def_field,primitive,primitive,add_sub_cancel_left,
    intervalIntegral.integral_interval_sub_left (q _ (by linarith) j) (q _ i (by linarith)),
    intervalIntegral.integral_of_le (by linarith : x≤x+h)]
  rfl

theorem ArcRegular.half (r : ArcRegular g C) (p : 0<h) (i : 0≤x) (j : x+h≤1)
    (l : x≤a) (u : a+h/2≤x+h) :
    |arcMean g a (h/2)-arcMean g x h| ≤ 2*C*h := by
  have s : arc a (h/2) ⊆ arc x h := Ioc_subset_Ioc l u
  have z := r.ints.mono_set (arcSub i j)
  have v := setIntegral_mono_set (z.sub (constArcInt _ _ (arcMean g x h))).abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall s)
  have d : 0<h/2 := by positivity
  have b : |(∫ t in arc a (h/2), g t)-(∫ _ in arc a (h/2), arcMean g x h)|≤C*h^2 := by
    rw [←integral_sub (z.mono_set s) (constArcInt _ _ _)]
    exact abs_integral_le_integral_abs.trans (v.trans (r.osc x h p i j))
  rw [arcConst d,arcIntegral d g,←mul_sub,abs_mul,abs_of_pos d] at b
  apply le_of_mul_le_mul_left _ d
  linarith

theorem ArcRegular.mid (r : ArcRegular g C) (i : x ∈ Icc (0:ℝ) 1) (j : y ∈ Icc (0:ℝ) 1)
    (q : y≠x) :
    |slope (primitive g) x ((x+y)/2)-slope (primitive g) x y|≤2*C*|y-x| := by
  rcases lt_or_gt_of_ne q with k|k
  · have p : 0<x-y := by linarith
    have l : y+(x-y)≤1 := by linarith [i.2]
    have u := r.half p j.1 l (a:=(x+y)/2) (by linarith) (by linarith)
    rw [←r.slopeEq (by positivity) (by linarith [j.1]) (by linarith),←r.slopeEq p j.1 l,
      show (x+y)/2+(x-y)/2=x by ring,show y+(x-y)=x by ring] at u
    rw [abs_sub_comm y x,abs_of_pos p,slope_comm _ x y,slope_comm _ x ((x+y)/2)]
    exact u
  have p : 0<y-x := by linarith
  have l : x+(y-x)≤1 := by linarith [j.2]
  have u := r.half p i.1 l (a:=x) le_rfl (by linarith)
  rw [←r.slopeEq (by positivity) i.1 (by linarith),←r.slopeEq p i.1 l,
    show x+(y-x)/2=(x+y)/2 by ring,show x+(y-x)=y by ring] at u
  rw [abs_of_pos p]
  exact u

#print axioms ArcRegular.slopeEq
#print axioms ArcRegular.half
#print axioms ArcRegular.mid
end Rhombus
