import RimConvergence

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}

theorem PolygonRim.origin {r : TraceData} (k : PolygonRim r) {t : ℝ} (h : 0≤t) :
    r.z t=((r.z 0).1-r.d*primitive r.Y t,(r.z 0).2+r.d*primitive r.X t) := by
  rcases h.eq_or_lt with e|p
  · rw [←e]
    simp [primitive]
  rw [primitive,primitive,intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le p.le]
  exact (k.run 0 t p).position

theorem RimConvergence.position (l : RimConvergence R φ c) {t : ℝ} (h : t ∈ Twice) :
    Tendsto (fun j => (R (φ j)).z t) atTop (𝓝 (c.z t)) := by
  have x := (l.rx.uniform l.seq.hypotheses.1).tendsto_at h
  have y := (l.ry.uniform l.seq.hypotheses.2.1).tendsto_at h
  exact ((l.start.fst_nhds.sub (l.speed.mul y)).prodMk_nhds
    (l.start.snd_nhds.add (l.speed.mul x))).congr'
    (Eventually.of_forall fun j => ((l.seq.good (φ j)).origin h.1).symm)

theorem RimConvergence.velocity (l : RimConvergence R φ c) (t : ℝ) :
    HasDerivAt c.z (-(c.d*c.Y t),c.d*c.X t) t :=
  (((l.ry.derivative t).const_mul c.d).const_sub c.o.1).prodMk
    (((l.rx.derivative t).const_mul c.d).const_add c.o.2)

theorem RimConvergence.cont (l : RimConvergence R φ c) : Continuous c.z :=
  continuous_iff_continuousAt.mpr fun t => (l.velocity t).continuousAt

theorem RimConvergence.closed (l : RimConvergence R φ c) {t : ℝ} (p : t ∈ Once) :
    c.z (t+1/2)=c.z t := by
  have i : t∈Twice := ⟨p.1,by linarith [p.2]⟩
  have j : t+1/2∈Twice := ⟨by linarith [p.1],by linarith [p.2]⟩
  exact tendsto_nhds_unique ((l.position j).congr'
    (Eventually.of_forall fun k => (l.seq.good (φ k)).period t)) (l.position i)

theorem RimConvergence.inside (l : RimConvergence R φ c) {t : ℝ} (i : t ∈ Twice) :
    c.z t∈plate :=
  (isClosed_le (by fun_prop : Continuous (fun p : Point => |p.1|+2*|p.2|))
    continuous_const).mem_of_tendsto (l.position i)
    (Eventually.of_forall fun k => (l.seq.good (φ k)).inside t)

theorem RimConvergence.order (l : RimConvergence R φ c) {a b t : ℝ}
    (i : a∈Twice) (j : b∈Twice) (k : t∈Twice) (p : a≤b) (q : b≤t) (v : t≤a+1/2) :
    side (c.z a) (c.z b) (c.z t) ≤ 0 := by
  have h : Continuous (fun z : Point × Point × Point => side z.1 z.2.1 z.2.2) := by
    unfold side pairing;fun_prop
  exact le_of_tendsto (h.continuousAt.tendsto.comp ((l.position i).prodMk_nhds
    ((l.position j).prodMk_nhds (l.position k)))) (Eventually.of_forall fun n =>
      (l.seq.good (φ n)).order a b t p q v)

#print axioms PolygonRim.origin
#print axioms RimConvergence.position
#print axioms RimConvergence.velocity
#print axioms RimConvergence.cont
#print axioms RimConvergence.closed
#print axioms RimConvergence.inside
#print axioms RimConvergence.order
end Rhombus
