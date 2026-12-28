import MeshMass

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.envComparison (l : RimConvergence R φ c) (k : Continuous g)
    (v : ∀ t, 0<g t) : mass (envelope c g) ≤ optimum*(c.d*swept 0 g (1/2)) := by
  have f := l.plateEnvelope k (fun t _ => v t)
  obtain ⟨B,h⟩ := isCompact_Icc.bddAbove_image (K:=Twice) k.continuousOn
  have b (t) (i : t∈Twice) : g t≤B := h (mem_image_of_mem _ i)
  by_contra! j
  let ε := (mass (envelope c g)-optimum*(c.d*swept 0 g (1/2)))/32
  have e : 0<ε := div_pos (sub_pos.mpr j) (by norm_num)
  obtain ⟨n,a,p,q,r⟩ := meshExists l.speedGood ((v _).trans_le (b _ RingEnd)) e
  obtain ⟨D,u,w⟩ := l.meshChain k v b p q r n le_rfl
  have x : c.z (1/2)=c.z 0 := by simpa using l.closed (t:=0) (left_mem_Icc.mpr (by norm_num))
  rw [q,x] at w
  rw [q] at u
  have y := (w.compare (f.lower e.le) (l.meshInside p q)).trans
    (mul_le_mul_of_nonneg_left u optimum_nonneg)
  have z := f.lowerMass e.le
  unfold ε at y z
  linarith

theorem Curve.gpos (c : Curve) (t : ℝ) : 0<c.g t := Real.exp_pos _

theorem RimConvergence.envelopeExact (l : RimConvergence R φ c) :
    mass (envelope c c.g)=optimum ∧ c.d*swept 0 c.g (1/2)=1 := by
  have p := l.envComparison l.gCont c.gpos
  have k := mul_le_mul_of_nonneg_left l.workUpper optimum_nonneg
  rw [mul_one] at k
  refine ⟨le_antisymm (p.trans k) l.massLower,le_antisymm l.workUpper ?_⟩
  apply le_of_mul_le_mul_left _ optimum_pos
  rw [mul_one]
  exact l.massLower.trans p

theorem RimConvergence.interiorPoint (l : RimConvergence R φ c) :
    ∃ z, 0<envelope c c.g z := by
  by_contra! h
  have e : envelope c c.g = fun _ => 0 := funext fun z => le_antisymm (h z) (envPos _ _ _)
  have v := optimum_pos.trans_le l.massLower
  simp [mass,e] at v

#print axioms RimConvergence.envComparison
#print axioms Curve.gpos
#print axioms RimConvergence.envelopeExact
#print axioms RimConvergence.interiorPoint
end Rhombus
