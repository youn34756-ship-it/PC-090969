import SharpSlices

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


def layers (c : Curve) (H : ℝ) :=
  (Ioc 0 H ×ˢ body c) ∩ {z : ℝ × Point | z.1≤depth c z.2}

def sectionArea (c : Curve) (t : ℝ) := volume.real (levelCore c t)

theorem RimConvergence.layerMeas (l : RimConvergence R φ c) (H : ℝ) :
    MeasurableSet (layers c H) := by
  have v : {z : ℝ × Point | z.1≤depth c z.2} =
      ⋂ r∈Twice, {z : ℝ × Point | z.1≤depthPlane c z.2 r} := by
    ext z
    obtain ⟨r,i,e,p⟩ := l.depthMin z.2
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h t j => h.trans (p t j),fun h => (h r i).trans_eq e.symm⟩
  unfold layers
  rw [v]
  apply (measurableSet_Ioc.prod (bodyClosed c).measurableSet).inter
  exact (isClosed_biInter (fun _ _ => isClosed_le continuous_fst
    (by unfold depthPlane pairing;fun_prop))).measurableSet

theorem RimConvergence.layerInt (l : RimConvergence R φ c) (H : ℝ) :
    Integrable ((layers c H).indicator (1 : ℝ × Point → ℝ)) (volume.prod volume) := by
  apply (integrable_indicator_iff (l.layerMeas H)).mpr
  refine integrableOn_const ?_
  have v : layers c H ⊆ Icc 0 H ×ˢ body c := fun _ h => ⟨Ioc_subset_Icc_self h.1.1,h.1.2⟩
  exact ((measure_mono v).trans_lt (isCompact_Icc.prod l.compactBody).measure_lt_top).ne

theorem RimConvergence.verticalLayers (l : RimConvergence R φ c) (H t : ℝ) :
    (∫ z : Point, (layers c H).indicator (1 : ℝ × Point → ℝ) (t,z)) =
    (Ioc 0 H).indicator (sectionArea c) t := by
  by_cases h : t∈Ioc 0 H
  · have w : (fun z : Point => (layers c H).indicator (1 : ℝ × Point → ℝ) (t,z)) =
        (levelCore c t).indicator 1 := by
      funext z
      rw [l.levelEq h.1.le]
      have a : (t,z)∈layers c H ↔ z∈body c ∩ {z | t≤depth c z} :=
        ⟨fun u => ⟨u.1.2,u.2⟩,fun u => ⟨⟨h,u.1⟩,u.2⟩⟩
      by_cases i : (t,z)∈layers c H
      · rw [indicator_of_mem i,indicator_of_mem (a.mp i)];rfl
      rw [indicator_of_notMem i,indicator_of_notMem (mt a.mpr i)]
    rw [w,integral_indicator_one (levelClosed c t).measurableSet,indicator_of_mem h];rfl
  rw [indicator_of_notMem h]
  simp [indicator,layers,h]

theorem RimConvergence.horizontalLayers (l : RimConvergence R φ c) {H : ℝ}
    (h : ∀ z∈body c, depth c z≤H) (z : Point) :
    (∫ t : ℝ, (layers c H).indicator (1 : ℝ × Point → ℝ) (t,z)) =
    (body c).indicator (depth c) z := by
  by_cases i : z∈body c
  · have w : (fun t : ℝ => (layers c H).indicator (1 : ℝ × Point → ℝ) (t,z)) =
        (Ioc 0 (depth c z)).indicator 1 := by
      funext t
      have q : (t∈Ioc 0 H ∧ t≤depth c z) ↔ t∈Ioc 0 (depth c z) :=
        ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans (h z i)⟩,a.2⟩⟩
      simp only [layers,indicator,mem_inter_iff,mem_prod,i,and_true,mem_ofPred_eq,q,Pi.one_apply]
    rw [w,integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,
      max_eq_left (l.depthNonneg i),indicator_of_mem i]
  rw [indicator_of_notMem i]
  simp [indicator,layers,i]

#print axioms RimConvergence.layerMeas
#print axioms RimConvergence.layerInt
#print axioms RimConvergence.verticalLayers
#print axioms RimConvergence.horizontalLayers
end Rhombus
