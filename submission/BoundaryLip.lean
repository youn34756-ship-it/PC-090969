import InverseArc

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.inverse (l : RimConvergence R φ c) :
    ∃ K>0, ∀ s∈Twice, ∀ t∈Twice, ∃ a∈Twice, ∃ b∈Twice,
    sameNode c s a ∧ sameNode c t b ∧ dist a b≤K*dist (c.z s) (c.z t) := by
  obtain ⟨K,p,h⟩ := l.shortInverse
  refine ⟨K,p,?_⟩
  intro s i t j
  obtain ⟨a,u,b,v,e,f,q⟩ := l.shortLift i j
  refine ⟨a,u,b,v,e,f,?_⟩
  rw [e.1,f.1,Real.dist_eq]
  rcases lt_trichotomy a b with d|d|d
  · rw [abs_of_neg (sub_neg.mpr d),neg_sub]
    exact h a u b v d (abs_sub_le_iff.mp q).2
  · simp [d]
  rw [abs_of_pos (sub_pos.mpr d),dist_comm]
  exact h b v a u d (abs_sub_le_iff.mp q).1

theorem RimConvergence.fieldLip (l : RimConvergence R φ c)
    {f : ℝ → ℝ} {A : NNReal} (h : LipschitzOnWith A f Twice)
    (e : ∀ a b, sameNode c a b → f a=f b) :
    ∃ L>0, ∀ s∈Twice, ∀ t∈Twice, |f s-f t|≤L*dist (c.z s) (c.z t) := by
  obtain ⟨K,p,w⟩ := l.inverse
  refine ⟨A*K+1,by positivity,?_⟩
  intro s i t j
  obtain ⟨a,u,b,v,d,g,q⟩ := w s i t j
  rw [e _ _ d,e _ _ g,←Real.dist_eq]
  apply (h.dist_le_mul a u b v).trans
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0≤(A:ℝ))).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

theorem RimConvergence.normalLip (l : RimConvergence R φ c) :
    ∃ L>0, ∀ s∈Twice, ∀ t∈Twice,
      |c.X s-c.X t|+|c.Y s-c.Y t|≤L*dist (c.z s) (c.z t) := by
  obtain ⟨a,p,u⟩ := l.fieldLip (l.rx.2.1.choose_spec.lipschitzOnWith (s:=Twice)) (fun _ _ h => h.2.1)
  obtain ⟨b,q,v⟩ := l.fieldLip (l.ry.2.1.choose_spec.lipschitzOnWith (s:=Twice)) (fun _ _ h => h.2.2.1)
  exact ⟨a+b,by positivity,fun s i t j => by rw [add_mul];exact add_le_add (u s i t j) (v s i t j)⟩

#print axioms RimConvergence.inverse
#print axioms RimConvergence.fieldLip
#print axioms RimConvergence.normalLip
end Rhombus
