import EnvelopeContinuity

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}

def excess (r : TraceData) (c : Curve) (z : Point) :=
  max 0 (r.u z-envelope c c.g z)

theorem RimConvergence.pointBound (l : RimConvergence R φ c) (z : Point)
    {a : ℝ} (i : envelope c c.g z<a) :
    ∀ᶠ j in atTop, (R (φ j)).u z < a := by
  by_contra! p
  have h : ∀ᵐ t ∂volume.restrict Twice, -face c c.g z t ≤ -a := by
    filter_upwards [l.fields,ae_restrict_mem (show MeasurableSet Twice from measurableSet_Icc)]
      with t w m
    have k := l.position m
    have u := tendsto_const_nhds (x:=z.1) (f:=atTop (α:=ℕ))
    have v := tendsto_const_nhds (x:=z.2) (f:=atTop (α:=ℕ))
    have q := (tendsto_const_nhds (x:=(0:ℝ))).max (w.2.2.neg.mul
      ((w.1.mul (u.sub k.fst_nhds)).add (w.2.1.mul (v.sub k.snd_nhds))))
    rw [neg_le_neg_iff]
    by_contra! b
    obtain ⟨j,e,s⟩ := (p.and_eventually (q.eventually (gt_mem_nhds b))).exists
    have y := (l.seq.good (φ j)).support t z (((envPos _ _ _).trans_lt i).trans_le e)
    exact (not_le.mpr s) (le_max_of_le_right (e.trans y))
  have d := fullIcc (l.faceCont l.gCont z).neg h
  exact (not_le.mpr i) (toEnvelope fun _ j => neg_le_neg_iff.mp (d _ j))

theorem RimConvergence.excessLimit (l : RimConvergence R φ c) (z : Point) :
    Tendsto (fun j => excess (R (φ j)) c z) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ i => Eventually.of_forall fun _ => i.trans_le (le_max_left _ _),?_⟩
  intro a i
  filter_upwards [l.pointBound z (lt_add_of_pos_right (envelope c c.g z) i)] with j p
  exact max_lt i (by linarith)

theorem RimConvergence.cap (l : RimConvergence R φ c) : PlateFunction (envelope c c.g) :=
  l.plateEnvelope l.gCont fun _ _ => Real.exp_pos _

#print axioms RimConvergence.pointBound
#print axioms RimConvergence.excessLimit
#print axioms RimConvergence.cap
end Rhombus
