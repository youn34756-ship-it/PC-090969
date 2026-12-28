import CurveMesh

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {n i : ℕ} {h B ε : ℝ} {g : ℝ → ℝ}

theorem RimConvergence.meshEdge (l : RimConvergence R φ c)
    (k : Continuous g) (v : ∀ t, 0<g t) (b : ∀ t∈Twice, g t≤B)
    (p : 0<h) (q : node h n=1/2) (e : 4*(c.d*h)*B≤ε) (j : i<n) :
    ∃ D, D≤c.d*swept (node h i) g (node h (i+1)) ∧
      Chain (meshPoints c n h) (lowerBy (envelope c g) ε)
        (c.z (node h i)) (c.z (node h (i+1))) D := by
  have a := oneTurn (node_mem p q j.le)
  have m := oneTurn (node_mem p q j)
  rw [node_next] at m
  have r := l.supported k v p a.1 m.2
  have t : endPoint (node h i) h c.d c.X c.Y (c.z (node h i)) = c.z (node h (i+1)) := by
    rw [node_next]
    exact (l.traced (le_add_of_nonneg_right p.le)).symm
  have u : arcMean g (node h i) h ≤ B := by
    have d := setIntegral_mono_on r.gi (constArcInt _ _ B) measurableSet_Ioc
      (fun t z => b t (Ioc_subset_Icc_self (arcSub a.1 m.2 z)))
    rw [arcConst p,arcIntegral p] at d
    exact le_of_mul_le_mul_left d p
  have x : c.z (node h i)∈meshPoints c n h := ⟨i,j.le,rfl⟩
  have y : c.z (node h (i+1))∈meshPoints c n h := ⟨i+1,j,rfl⟩
  have z := l.meshOrder p q j
  rw [←t] at y z
  have d := r.inscribed x y z u e
  rw [t] at d
  rw [node_next] at d ⊢
  exact d

theorem RimConvergence.meshChain (l : RimConvergence R φ c)
    (k : Continuous g) (v : ∀ t, 0<g t) (b : ∀ t∈Twice, g t≤B)
    (p : 0<h) (q : node h n=1/2) (e : 4*(c.d*h)*B≤ε) (i : ℕ) (j : i+1≤n) :
    ∃ D, D≤c.d*swept 0 g (node h (i+1)) ∧ Chain (meshPoints c n h)
      (lowerBy (envelope c g) ε) (c.z 0) (c.z (node h (i+1))) D := by
  induction i with
  | zero =>
    simpa only [show node h 0=0 by simp [node]] using l.meshEdge k v b p q e (i:=0) j
  | succ i ih =>
    obtain ⟨D,f,r⟩ := ih (by omega)
    obtain ⟨E,u,w⟩ := l.meshEdge k v b p q e (i:=i+1) j
    refine ⟨D+E,(add_le_add f u).trans ?_,r.join w⟩
    have x := (node_mem p q (show i+1≤n by omega)).1
    have y := node_mono p (Nat.le_succ (i+1))
    have z := intervalIntegral.integral_add_adjacent_intervals
      (k.intervalIntegrable 0 (node h (i+1)) (μ:=volume)) (k.intervalIntegrable _ (node h (i+1+1)))
    rw [intervalIntegral.integral_of_le x,intervalIntegral.integral_of_le y,
      intervalIntegral.integral_of_le (x.trans y)] at z
    unfold swept
    rw [←mul_add,z]

#print axioms RimConvergence.meshEdge
#print axioms RimConvergence.meshChain
end Rhombus
