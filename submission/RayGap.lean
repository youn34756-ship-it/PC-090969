import RayCover

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}

theorem RimConvergence.rayConcave (l : RimConvergence R φ c)
    (i : s∈Twice) (a : 0<h) (m : t<0)
    (p : 0<envelope c c.g (c.z s+(t-h) • v)) :
    -t*envelope c c.g (c.z s+(t-h) • v)≤(h-t)*envelope c c.g (c.z s+t • v) := by
  have n : 0<h-t := by linarith
  have b : c.z s∈body c := fun _ j => l.normals j i
  have e := (capConcave c c.gpos).2 b (l.bodyOfPos p)
    (div_nonneg a.le n.le) (div_nonneg (neg_nonneg.mpr m.le) n.le)
    (by rw [←add_div,←sub_eq_add_neg,div_self n.ne'])
  have f : (h/(h-t)) • c.z s+(-t/(h-t)) • (c.z s+(t-h) • v)=c.z s+t • v := by
    rw [smul_add,←add_assoc,←add_smul,smul_smul,←add_div,←sub_eq_add_neg,div_self n.ne',one_smul,
      show -t/(h-t)*(t-h)=t by field_simp;ring]
  rw [f,envZero c c.g i,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,div_mul_eq_mul_div] at e
  rw [mul_comm (h-t)]
  exact (div_le_iff₀ n).mp e

theorem RimConvergence.rayGap (l : RimConvergence R φ c) (a : 0<h)
    (i : s∈Twice) (d : 0<dotN c v s) (j : t∈Icc (-h) h) :
    gapAt c v h (c.z s+t • v)≤(h-|t|)*c.g s*dotN c v s := by
  have q := c.gpos s
  have n := envPos c c.g (c.z s+t • v)
  have f : envelope c c.g (c.z s+(t+h) • v)≤0 := by
    by_contra! b
    have k := l.positiveIff.mp b s i
    rw [rayBase] at k
    exact (mul_nonneg (by linarith [j.1]) d.le).not_gt k
  have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mpr j)) q.le) d.le
  rw [gapAt,add_assoc,←add_smul,add_assoc (c.z s),←add_smul,←sub_eq_add_neg]
  refine max_le u ?_
  rcases (envPos c c.g (c.z s+(t-h) • v)).eq_or_lt with p|p
  · linarith
  have r := envSupports p i
  rw [rayBase] at r
  rcases le_or_gt 0 t with m|m
  · rw [abs_of_nonneg m]
    linarith
  have k := l.rayConcave i a m p
  rw [abs_of_neg m]
  apply le_of_mul_le_mul_left _ (show 0<h-t by linarith)
  have j1 : 0≤h+t := by linarith [j.1]
  have j2 : 0<h-t := by linarith
  linear_combination (h-t)*f+2*k+(h+t)*r

theorem RimConvergence.onWindow (l : RimConvergence R φ c) (a : 0<h)
    (i : x∈window c v h) :
    gapAt c v h (ray c v x)≤(h-|x.2|)*c.g x.1*dotN c v x.1 :=
  l.rayGap a (oneTurn (Ico_subset_Icc_self i.1.1)) i.1.2 i.2

#print axioms RimConvergence.rayConcave
#print axioms RimConvergence.rayGap
#print axioms RimConvergence.onWindow
end Rhombus
