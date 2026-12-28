import ExceptionalLevels

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def edgeLevels (c : Curve) (a b : ℝ) :=
  c.g '' {t∈Ioo 0 1 | a*(c.z t).1+b*(c.z t).2=2}

def wallLevels (c : Curve) := c.g '' {t∈Ioo 0 1 | |(c.z t).1|+2*|(c.z t).2|=2}

theorem RimConvergence.edgeFinite (l : RimConvergence R φ c)
    (a b : ℝ) (v : |a|=1) (w : |b|=2) : (edgeLevels c a b).Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨s,⟨i,e⟩,rfl⟩ _ ⟨t,⟨j,h⟩,rfl⟩
  have f : IsMaxOn (fun r => pairing a b (c.z s) (c.z r)) Twice s := by
    intro r k
    have x := le_abs_self (a*(c.z r).1)
    have y := le_abs_self (b*(c.z r).2)
    rw [abs_mul,v,one_mul] at x
    rw [abs_mul,w] at y
    have d : |(c.z r).1|+2*|(c.z r).2|≤2 := l.inside k
    change pairing a b (c.z s) (c.z r) ≤ pairing a b (c.z s) (c.z s)
    unfold pairing
    linarith only [x,y,d,e]
  have d := (f.isLocalMax (Icc_mem_nhds i.1 i.2)).hasDerivAt_eq_zero
    (l.pairDerivative a b (c.z s) s)
  have p : a*c.Y s-b*c.X s=0 := (mul_eq_zero.mp
    (show c.d*(a*c.Y s-b*c.X s)=0 by linarith only [d])).resolve_left l.speedGood.ne'
  apply l.contactSlope (Ioo_subset_Icc_self i) (Ioo_subset_Icc_self j)
  apply (mul_eq_zero.mp (show a*pairing (c.X s) (c.Y s) (c.z s) (c.z t)=0 from ?_)).resolve_left
    (abs_pos.mp (by rw [v];norm_num))
  unfold pairing
  linear_combination c.X s*(h-e) + ((c.z t).2-(c.z s).2)*p

theorem RimConvergence.wallsFinite (l : RimConvergence R φ c) : (wallLevels c).Finite := by
  have p (a b : ℝ) (v : |a|=1) (w : |b|=2) := l.edgeFinite a b v w
  apply ((((p 1 2 (by norm_num) (by norm_num)).union
    (p 1 (-2) (by norm_num) (by norm_num))).union
    (p (-1) 2 (by norm_num) (by norm_num))).union
    (p (-1) (-2) (by norm_num) (by norm_num))).subset
  rintro _ ⟨t,⟨i,e⟩,rfl⟩
  rcases le_total 0 (c.z t).1 with x|x <;> rcases le_total 0 (c.z t).2 with y|y
  · exact Or.inl (Or.inl (Or.inl ⟨t,⟨i,by rw [abs_of_nonneg x,abs_of_nonneg y] at e;linarith⟩,rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨t,⟨i,by rw [abs_of_nonneg x,abs_of_nonpos y] at e;linarith⟩,rfl⟩))
  · exact Or.inl (Or.inr ⟨t,⟨i,by rw [abs_of_nonpos x,abs_of_nonneg y] at e;linarith⟩,rfl⟩)
  exact Or.inr ⟨t,⟨i,by rw [abs_of_nonpos x,abs_of_nonpos y] at e;linarith⟩,rfl⟩

#print axioms RimConvergence.edgeFinite
#print axioms RimConvergence.wallsFinite
end Rhombus
