import UnorderedRim

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure AngleStep (a b : Point) : Prop where
  turn : a.2*b.1 ≤ a.1*b.2
  seam : a.2=0 → b.2=0 → a.1<0 → b.1<0

def Upper (a : Point) := 0≤a.2 ∧ (a.2=0 → a.1≠0)

theorem AngleStep.trans {a b c : Point} (p : AngleStep a b) (q : AngleStep b c)
    (i : Upper a) (j : Upper b) (k : Upper c) : AngleStep a c := by
  rcases j.1.eq_or_lt with e|e
  · have f := j.2 e.symm
    rcases lt_or_gt_of_ne f with h|h
    · have u : c.2=0 := by
        by_contra! m
        have t := q.turn
        rw [←e,zero_mul] at t
        exact (mul_neg_of_neg_of_pos h (k.1.lt_of_ne (Ne.symm m))).not_ge t
      have v := q.seam e.symm u h
      refine ⟨by rw [u,mul_zero];exact mul_nonpos_of_nonneg_of_nonpos i.1 v.le,?_⟩
      exact fun _ _ _ => v
    have u : a.2=0 := by
      by_contra! m
      have t := p.turn
      rw [←e,mul_zero] at t
      exact (mul_pos (i.1.lt_of_ne (Ne.symm m)) h).not_ge t
    have v := lt_of_le_of_ne (le_of_not_gt (fun a => h.not_ge (p.seam u e.symm a).le)) (Ne.symm (i.2 u))
    refine ⟨by rw [u,zero_mul];exact mul_nonneg v.le k.1,?_⟩
    exact fun _ _ z => (v.not_ge z.le).elim
  constructor
  · apply le_of_mul_le_mul_left _ e
    linarith only [mul_le_mul_of_nonneg_right p.turn k.1,mul_le_mul_of_nonneg_left q.turn i.1]
  intro u v
  have x := p.turn
  rw [u,zero_mul] at x
  exact fun h => ((nonneg_of_mul_nonneg_left x e).not_gt h).elim

#print axioms AngleStep.trans
end Rhombus
