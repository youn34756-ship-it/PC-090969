import ApproxPlane

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def node (h : ℝ) (i : ℕ) := i*h
def meshPoints (c : Curve) (n : ℕ) (h : ℝ) :=
  (fun i => c.z (node h i)) '' Iic n

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {n i : ℕ} {h : ℝ}

theorem node_next (h : ℝ) (i : ℕ) : node h (i+1)=node h i+h := by simp [node,add_mul]
theorem node_mono (p : 0<h) : Monotone (node h) :=
  fun _ _ j => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) p.le

theorem node_mem (p : 0<h) (q : node h n=1/2) (j : i≤n) : node h i∈Once :=
  ⟨by unfold node;positivity,(node_mono p j).trans_eq q⟩

theorem triangular (a b t : Point) : side a b t=side t a b := by
  unfold side pairing;ring

theorem RimConvergence.meshOrder (l : RimConvergence R φ c) (p : 0<h) (q : node h n=1/2)
    (j : i<n) : ∀ z∈meshPoints c n h, side (c.z (node h i)) (c.z (node h (i+1))) z ≤ 0 := by
  rintro _ ⟨t,ht,rfl⟩
  have u := node_mem p q j.le
  have v := node_mem p q j
  have w := node_mem p q ht
  change side (c.z (node h i)) (c.z (node h (i+1))) (c.z (node h t)) ≤ 0
  rcases le_or_gt t i with a|a
  · rw [triangular]
    exact l.order (oneTurn w) (oneTurn u) (oneTurn v) (node_mono p a)
      (node_mono p (Nat.le_succ _)) (by linarith [v.2,w.1])
  exact l.order (oneTurn u) (oneTurn v) (oneTurn w) (node_mono p (Nat.le_succ _))
    (node_mono p a) (by linarith [u.1,w.2])

theorem RimConvergence.meshInside (l : RimConvergence R φ c) (p : 0<h) (q : node h n=1/2) :
    meshPoints c n h ⊆ plate := by
  rintro _ ⟨t,ht,rfl⟩
  exact l.inside (oneTurn (node_mem p q ht))

#print axioms node_next
#print axioms node_mono
#print axioms node_mem
#print axioms triangular
#print axioms RimConvergence.meshOrder
#print axioms RimConvergence.meshInside
end Rhombus
