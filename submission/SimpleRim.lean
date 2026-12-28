import RimCoverage

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.forward (l : RimConvergence R φ c) (i : s∈Twice) {a b : ℝ}
    (j : a∈Once) (k : b∈Once) (w : ∀ r∈Icc a b, contact c s r) :
    StrictMonoOn (tangentGap c s) (Icc a b) := by
  have d (r : ℝ) : HasDerivAt (tangentGap c s) _ r :=
    l.pairDerivative (-c.Y s) (c.X s) (c.z s) r
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => (d t).continuousAt.continuousWithinAt)
  intro r h
  have m := interior_subset h
  have u : r∈Once := ⟨j.1.trans m.1,m.2.trans k.2⟩
  obtain ⟨x,y⟩ := l.sameNormal i (oneTurn u) (w r m)
  rw [(d r).deriv,←x,←y]
  convert l.speedGood using 1
  linear_combination c.d*(l.unit _ i)

theorem RimConvergence.simple (l : RimConvergence R φ c)
    (i : s∈Once) (j : t∈Once) (p : s<t) (e : c.z s=c.z t) : s=0 ∧ t=1/2 := by
  have z : (0:ℝ)∈Once := left_mem_Icc.mpr (by norm_num)
  have m : (1/2:ℝ)∈Once := right_mem_Icc.mpr (by norm_num)
  have u := l.forward (oneTurn i) z i (fun r hr =>
    l.duplicateLine i j ⟨hr.1,hr.2.trans i.2⟩ p (Or.inl hr.2) e)
  have v := l.forward (oneTurn i) j m (fun r hr =>
    l.duplicateLine i j ⟨j.1.trans hr.1,hr.2⟩ p (Or.inr hr.1) e)
  have a := left_mem_Icc.mpr i.1
  have b := right_mem_Icc.mpr i.1
  have f := left_mem_Icc.mpr j.2
  have g := right_mem_Icc.mpr j.2
  have h : tangentGap c s s=tangentGap c s t := by
    unfold tangentGap
    exact congrArg _ e
  have o : tangentGap c s (1/2)=tangentGap c s 0 := by
    have w : c.z (1/2)=c.z 0 := by simpa using l.closed z
    unfold tangentGap
    rw [w]
  have x := u.monotoneOn a b i.1
  have y := v.monotoneOn f g j.2
  exact ⟨u.injOn b a (by linarith),v.injOn f g (by linarith)⟩

theorem RimConvergence.oneCircuit (l : RimConvergence R φ c) :
    InjOn c.z (Ico 0 (1/2)) := by
  intro s i t j e
  rcases lt_trichotomy s t with a|a|a
  · exact (j.2.ne (l.simple (Ico_subset_Icc_self i) (Ico_subset_Icc_self j) a e).2).elim
  · exact a
  exact (i.2.ne (l.simple (Ico_subset_Icc_self j) (Ico_subset_Icc_self i) a e.symm).2).elim

#print axioms RimConvergence.forward
#print axioms RimConvergence.simple
#print axioms RimConvergence.oneCircuit
end Rhombus
